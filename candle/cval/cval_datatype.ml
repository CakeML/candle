(* ========================================================================= *)
(* The cval translator, part 6: datatypes made by define_type.               *)
(*                                                                           *)
(* For a type ty = (A1,..,Ak)n, cval_define_from_to ty defines               *)
(*   cval_from_n f1 .. fj x   the encoding (fi encode the type parameters    *)
(*                            the constructors use),                         *)
(*   cval_to_n t1 .. tj v     the decoding (HOL4's to-function: constructor  *)
(*                            tests by cval_has_shape, ARB outside the image *)
(*                            of the encoding; ti decode the parameters),    *)
(*   cval_case_n g1 .. gm x   the case constant, gi for the i-th constructor,*)
(* proves from_to and the rep theorems for the constructors and the case     *)
(* constant, and adds them to the databases. Constructor i (from 0) is       *)
(* encoded as Cexp_num i without arguments, else as the right-nested pairs   *)
(* of Cexp_num i and its arguments, without the tag when it has two or more  *)
(* arguments and every other constructor has none (HOL4's encoding).         *)
(*                                                                           *)
(* Adapted from HOL4's cv_typeLib.sml (define_from_to, cv_rep_case_for)      *)
(* (src/num/theories/cv_compute/automation, BSD licence).                    *)
(* ========================================================================= *)

needs "candle/cval/cval_trans.ml";;

let cval_builtin_types = ["list"; "option"; "sum"; "prod"; "num"; "bool";
                          "1"; "char"; "int"; "fun"; "cval"];;

let cval_datatypes =
  ref ([] : (string * (thm * thm * thm * thm)) list);;
  (* name -> from definition, to definition, from_to, case definition *)

(* The clauses of a recursion theorem; the type a clause constructs. *)
let cval_rec_clauses rth = conjuncts(snd(strip_exists(snd(strip_forall(concl rth)))));;
let cval_clause_con cl = fst(strip_comb(rand(lhs(snd(strip_forall cl)))));;
let cval_clause_ty cl = type_of(rand(lhs(snd(strip_forall cl))));;

(* The constructors of the type named n, in order, at its declared type. A  *)
(* recursion theorem of mutual or nested types also has the clauses of the   *)
(* other types; they are left out.                                           *)
let cval_constructors n =
  let _,_,rth = assoc n !inductive_type_store in
  let mine = filter (fun cl -> fst(dest_type(cval_clause_ty cl)) = n)
                    (cval_rec_clauses rth) in
  cval_clause_ty(hd mine), map cval_clause_con mine, rth;;

let cval_arg_tys c = fst(splitlist dest_fun_ty (type_of c));;

(* The cases theorem of a type named n, specialised to x. For mutual or      *)
(* nested types, cases n has a conjunct for each type of the family.         *)
let cval_cases_spec n x =
  try SPEC x (find (fun th -> type_of(fst(dest_forall(concl th))) = type_of x)
                   (CONJUNCTS(cases n)))
  with Failure _ ->
    let m = fst(dest_type(type_of x)) in
    if m = "prod" then ISPEC x PAIR_SURJECTIVE else ISPEC x (cases m);;

(* HOL Light has no injectivity theorem for a type without a constructor     *)
(* with arguments, nor a distinctness theorem for one with one constructor.  *)
let cval_injectivity n = try [injectivity n] with Failure _ -> [];;
let cval_distinctness n = try [distinctness n] with Failure _ -> [];;

let rec cval_mk_pairs l =
  match l with
    [] -> `Cexp_num 0`
  | [x] -> x
  | x::xs -> mk_comb(mk_comb(`Cexp_pair`, x), cval_mk_pairs xs);;

let cval_is_headless cs c =
  length(cval_arg_tys c) >= 2 &&
  forall (fun c' -> c' = c || cval_arg_tys c' = []) cs;;

(* The encoder definition of a type operator; an auxiliary type (op) of a    *)
(* nested family is encoded by an instance of it.                            *)
let cval_from_def_of op =
  match op with
    "list" -> cval_from_list_def
  | "option" -> cval_from_option_def
  | "sum" -> cval_from_sum_def
  | "prod" -> CVAL_FROM_PAIR
  | _ -> let gen_ty,_,_ = cval_constructors op in
         !cval_define_from_to_hook gen_ty;
         let fd,_,_,_ = assoc op !cval_datatypes in fd;;

(* The decoder equation of a type operator, to t1 .. tk v = if .. (HOL4's    *)
(* get_to_* lemmas for the builtins); an auxiliary type of a nested family   *)
(* is decoded by an instance of it.                                          *)
let cval_to_eq_of op =
  match op with
    "list" -> GSYM CVAL_GET_TO_LIST
  | "option" -> GSYM CVAL_GET_TO_OPTION
  | "sum" -> GSYM CVAL_GET_TO_SUM
  | "prod" -> GSYM CVAL_GET_TO_PAIR
  | _ -> let _,td,_,_ = assoc op !cval_datatypes in td;;

let CVAL_SIZE_IND = prove
 (`!P. (!v. (!w. cval_sum_size w < cval_sum_size v ==> P w) ==> P v)
       ==> !v. P v`,
  GEN_TAC THEN MP_TAC(ISPEC `cval_sum_size` WF_MEASURE) THEN
  REWRITE_TAC[WF_IND; MEASURE] THEN
  DISCH_THEN(MATCH_ACCEPT_TAC o SPEC `P:cval->bool`));;

(* Termination of the decoders (HOL4's WF_REL_TAC with cv_size): every       *)
(* recursive call is on a component of the argument that its guard shows to  *)
(* be a pair.                                                                *)
let cval_to_wf_tac =
  EXISTS_TAC `MEASURE (\p:num#cval. cval_sum_size (SND p))` THEN
  REWRITE_TAC[WF_MEASURE; MEASURE; SND] THEN
  REWRITE_TAC[CVAL_HAS_SHAPE_EXPAND] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[cexp_fst_def; cexp_snd_def; CVAL_SUM_SIZE_CLAUSES] THEN
  ARITH_TAC;;

(* A branch of an auxiliary decoder: after the guards, each call of an       *)
(* auxiliary decoder in auxcs is on a component of the argument, where the   *)
(* induction hypothesis applies.                                             *)
let cval_to_aux_leaf_tac auxcs =
  RULE_ASSUM_TAC(REWRITE_RULE[CVAL_HAS_SHAPE_EXPAND]) THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_exists o concl))) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    let c = concl th in
    is_eq c && is_var(lhs c) && type_of(lhs c) = `:cval` &&
    not(vfree_in (lhs c) (rhs c))))) THEN
  REWRITE_TAC[cexp_fst_def; cexp_snd_def] THEN
  W(fun (asl,w) ->
    let is_ih th = is_forall(concl th) &&
                   is_imp(snd(dest_forall(concl th))) in
    let ih = snd(find (is_ih o snd) asl) in
    let vexp = rand(rand(fst(dest_imp(snd(dest_forall(concl ih)))))) in
    let calls = find_terms (fun t -> is_comb t &&
                  mem (fst(strip_comb t)) auxcs &&
                  not(can dest_fun_ty (type_of t))) w in
    let fact c =
      let a = rand c in
      let lt = mk_comb(mk_comb(`(<):num->num->bool`, mk_comb(`cval_sum_size`, a)),
                       mk_comb(`cval_sum_size`, vexp)) in
      MP (SPEC a ih) (prove(lt, REWRITE_TAC[CVAL_SUM_SIZE_CLAUSES] THEN ARITH_TAC)) in
    REWRITE_TAC(map fact (setify calls))) THEN
  REWRITE_TAC[];;

exception Cval_unused_tyvars of hol_type list;;

let pp_exn e =
  match e with
  | Cval_unused_tyvars tys ->
      Pretty_printer.app_block "Cval_unused_tyvars"
        [Pretty_printer.pp_string (String.concat ", " (map string_of_type tys))]
  | _ -> pp_exn e;;

(* The family of n: the types its recursion theorem constructs, n's own      *)
(* (mutual) types and the auxiliary instances of other operators that nested *)
(* recursion goes through. The encoders of the family are defined together:  *)
(* an own type's by its constructors, an auxiliary type's as the instance of *)
(* its operator's encoder, which it is then proved equal to. The decoders    *)
(* (HOL4's to-functions) are defined together likewise; an auxiliary        *)
(* type's is proved equal to its operator's when their equations coincide,  *)
(* and otherwise stays a constant of its own. Returns, for each own type:   *)
(* name, encoder clauses, decoder equation, from_to, type, constructors,    *)
(* encoder parameters, encoder constant. The type variables in ign get no    *)
(* encoder parameter.                                                        *)
let cval_define_family_ign ign n =
  let _,ind,rth = assoc n !inductive_type_store in
  let cls = cval_rec_clauses rth in
  let rec uniq acc l = match l with
      [] -> rev acc
    | h::t -> if mem h acc then uniq acc t else uniq (h::acc) t in
  let tys = uniq [] (map cval_clause_ty cls) in
  let is_own ty =
    try let _,_,r = assoc (fst(dest_type ty)) !inductive_type_store in
        concl r = concl rth
    with Failure _ -> false in
  let own = filter is_own tys and aux = filter (not o is_own) tys in
  let ops = map (fst o dest_type) aux in
  if length (setify ops) < length ops then
    failwith ("cval_define_from_to: " ^ n ^ " nests a type operator at two " ^
              "types, which new_recursive_definition does not support") else
  let cons_of ty = map cval_clause_con (filter (fun cl -> cval_clause_ty cl = ty) cls) in
  let arg_tys = itlist (union o cval_arg_tys o cval_clause_con) cls [] in
  let tyvars = filter (fun v -> exists (occurs_in v) arg_tys && not (mem v ign))
                      (snd(dest_type(hd own))) in
  let rec ensure ty =
    if is_vartype ty || mem ty tys then () else
    let op, args = dest_type ty in
    do_list ensure args;
    if not(mem op cval_builtin_types) && can (assoc op) !inductive_type_store &&
       not(can (assoc op) !cval_datatypes)
    then (cval_print Cval_verbose ("Interrupting " ^ n ^ " since " ^ op ^ " needed.\n");
          !cval_define_from_to_hook ty;
          cval_print Cval_verbose ("Continuing " ^ n ^ " since " ^ op ^ " exists.\n")) in
  do_list ensure arg_tys;
  (* HOL4's check_for_fun_ty: a constructor argument of a type with no      *)
  (* encoding that contains a function type makes the constructor           *)
  (* higher-order.                                                          *)
  let check_for_fun_ty c =
    let bad = filter (fun ty ->
                not (mem ty tys) && cval_contains_fun_ty ty &&
                (try ignore(cval_from_to_lookup ty); false
                 with Cval_missing_from_to _ -> true))
                (cval_arg_tys c) in
    if bad <> [] then
     (cval_print Cval_silent ("Unable to define cv from/to definition for type " ^
                              string_of_type (snd(splitlist dest_fun_ty (type_of c))) ^
                              ".\n");
      cval_print Cval_silent ("Constructor " ^ fst(dest_const c) ^
                              " is higher-order due to the following argument types:\n");
      do_list (fun ty -> cval_print Cval_silent ("\n  " ^ string_of_type ty ^ "\n")) bad;
      cval_print Cval_silent "\n";
      failwith ("cval_define_from_to: constructor " ^ fst(dest_const c) ^
                " is higher-order")) in
  do_list check_for_fun_ty (map cval_clause_con cls);
  let encs = map (fun v -> mk_var("f_" ^ dest_vartype v, mk_fun_ty v `:cval`)) tyvars in
  let assums = map (fun v -> ASSUME(list_mk_icomb "cval_from_to"
                [mk_var("f_" ^ dest_vartype v, mk_fun_ty v `:cval`);
                 mk_var("t_" ^ dest_vartype v, mk_fun_ty `:cval` v)])) tyvars in
  let first_name = fst(dest_type(hd own)) in
  let fname ty =
    if mem ty own then "cval_from_" ^ fst(dest_type ty)
    else "cval_from_" ^ first_name ^ "_aux" ^ string_of_int (index ty aux) in
  let fty ty = itlist (mk_fun_ty o type_of) encs (mk_fun_ty ty `:cval`) in
  let fapp ty = list_mk_comb(mk_var(fname ty, fty ty), encs) in
  let capp ty = list_mk_comb(mk_mconst(fname ty, fty ty), encs) in
  let enc_std ty =
    let th = itlist PROVE_HYP assums (cval_from_to_for ty) in
    rand(rator(concl th)) in
  let enc_fn ty = if mem ty tys then fapp ty else enc_std ty in
  (* The clauses of an own type. *)
  let own_clauses ty =
    let cs = cons_of ty in
    map2 (fun i c ->
      let ats = cval_arg_tys c in
      let args = map (fun (k,t) -> mk_var("a" ^ string_of_int k, t))
                     (zip (0--(length ats - 1)) ats) in
      let parts = map2 (fun t a -> mk_comb(enc_fn t, a)) ats args in
      let tag = mk_comb(`Cexp_num`, mk_small_numeral i) in
      let rhs = if cval_is_headless cs c then cval_mk_pairs parts
                else cval_mk_pairs (tag :: parts) in
      list_mk_forall(args, mk_eq(mk_comb(fapp ty, list_mk_comb(c, args)), rhs)))
    (0--(length cs - 1)) cs in
  (* The clauses of an auxiliary type: its operator's, instantiated. *)
  let op_clause ty cl =
    let e = snd(strip_forall cl) in
    let l = lhs e in
    let fc, es = strip_comb(rator l) in
    let ti = type_match (type_of(rand l)) ty [] in
    let es' = map (inst ti) es in
    let new_es = map (fun ev -> enc_fn (fst(dest_fun_ty(type_of ev)))) es' in
    let e1 = subst (zip new_es es') (inst ti e) in
    let e2 = subst [fapp ty, list_mk_comb(inst ti fc, new_es)] e1 in
    list_mk_forall(subtract (frees e2)
                     (encs @ map (fun t -> mk_var(fname t, fty t)) tys), e2) in
  let aux_clauses ty =
    map (op_clause ty) (conjuncts(concl(cval_from_def_of(fst(dest_type ty))))) in
  let from_tm = list_mk_conj(flat(map own_clauses own) @ flat(map aux_clauses aux)) in
  (* HOL4's check of the type variables' encoders (UnusedTypeVars): with the *)
  (* family's own encoders masked, an encoder that no clause uses is         *)
  (* dropped, and the family defined again without its type variable.        *)
  let masked = subst (map (fun ty -> genvar(type_of(fapp ty)), fapp ty) tys) from_tm in
  let unused = filter (fun e -> not (vfree_in e masked)) encs in
  if ign = [] && unused <> [] then
    raise (Cval_unused_tyvars (map (fst o dest_fun_ty o type_of) unused)) else
  let from_all = new_recursive_definition rth from_tm in
  let op_defs = map (cval_from_def_of o fst o dest_type) aux in
  (* The standard encoder of a family type, with the defined constants. *)
  let rec std ty =
    if mem ty own then capp ty
    else if mem ty aux then
      let d = cval_from_def_of(fst(dest_type ty)) in
      let l = lhs(snd(strip_forall(hd(conjuncts(concl d))))) in
      let fc, es = strip_comb(rator l) in
      let ti = type_match (type_of(rand l)) ty [] in
      list_mk_comb(inst ti fc,
                   map (fun ev -> std(fst(dest_fun_ty(type_of(inst ti ev))))) es)
    else enc_std ty in
  let ind_tys = map (fun c -> type_of(fst(dest_forall c)))
                    (conjuncts(rand(snd(strip_forall(concl ind))))) in
  (* The auxiliary encoders are the standard ones. *)
  let aux_eqs =
    if aux = [] then [] else
    let goal = list_mk_conj(map (fun ty ->
                 let x = mk_var("x", ty) in
                 mk_forall(x, if mem ty aux then mk_eq(mk_comb(capp ty, x),
                                                       mk_comb(std ty, x))
                              else `T`)) ind_tys) in
    let th = prove(goal, MATCH_MP_TAC ind THEN REPEAT CONJ_TAC THEN
                         REPEAT STRIP_TAC THEN ASM_REWRITE_TAC(from_all :: op_defs)) in
    filter (fun th -> not(is_const(snd(dest_forall(concl th))))) (CONJUNCTS th) in
  let own_def ty =
    let c = mk_mconst(fname ty, fty ty) in
    let mine = filter (fun th -> repeat rator(lhs(snd(strip_forall(concl th)))) = c)
                      (CONJUNCTS from_all) in
    PURE_REWRITE_RULE aux_eqs (end_itlist CONJ mine) in
  let own_defs = map own_def own in
  (* The decoders (HOL4's to-functions), with parameters t_A decoding the     *)
  (* type variables. A family type's decoder tests its argument v            *)
  (* constructor by constructor (an auxiliary type's are its operator's):    *)
  (* v = Cexp_num i for a constant, cval_has_shape for a constructor with    *)
  (* arguments, the constructors whose arguments involve the family first,   *)
  (* the last shape test weakened to the shape alone, and ARB last when      *)
  (* every constructor involves the family or the type is a sum. In the      *)
  (* bodies the family's decoders are the variables xvar ty.                 *)
  let step s tm tac =
    try prove(tm, tac)
    with Failure m -> failwith ("cval_define_from_to " ^ n ^ ", " ^ s ^ ": " ^ m) in
  let ants = map concl assums in
  let decs = map (fun v -> mk_var("t_" ^ dest_vartype v, mk_fun_ty `:cval` v))
                 tyvars in
  let v = mk_var("v", `:cval`) in
  let xvar ty = mk_var("x" ^ string_of_int (index ty tys), mk_fun_ty `:cval` ty) in
  let xvars = map xvar tys in
  let dec_std ty = rand(concl(itlist PROVE_HYP assums (cval_from_to_for ty))) in
  let dec_var ty = if mem ty tys then xvar ty else dec_std ty in
  let op_parts ty =
    let eq = cval_to_eq_of (fst(dest_type ty)) in
    let l, r = dest_eq(snd(strip_forall(concl eq))) in
    let fc, args = strip_comb l in
    let ti = type_match (type_of l) ty [] in
    eq, inst ti fc, map (inst ti) (butlast args), inst ti (last args), inst ti r in
  let op_inst dec ty =
    let _, fc, es, _, _ = op_parts ty in
    list_mk_comb(fc, map (fun e -> dec (snd(dest_fun_ty(type_of e)))) es) in
  (* The operator's decoder equation at an auxiliary type, its parameters   *)
  (* the family's decoders.                                                 *)
  let op_body ty =
    let _, _, es, vv, r = op_parts ty in
    let r1 = subst ((v, vv) :: map (fun e -> dec_var(snd(dest_fun_ty(type_of e))), e) es) r in
    subst [xvar ty, op_inst dec_var ty] r1 in
  (* The constructors of a family type in the order of their tags: an       *)
  (* auxiliary type's are its operator's.                                   *)
  let tag_cons ty =
    if mem ty own then cons_of ty else
    let op = fst(dest_type ty) in
    let gen_ty, cs = match op with
        "list" -> `:A list`, [`NIL:A list`; `CONS:A->A list->A list`]
      | "option" -> `:A option`, [`NONE:A option`; `SOME:A->A option`]
      | "sum" -> `:A+B`, [`INL:A->A+B`; `INR:B->A+B`]
      | "prod" -> `:A#B`, [mk_const(",", [])]
      | _ -> let g, cs, _ = cval_constructors op in g, cs in
    map (inst (type_match gen_ty ty [])) cs in
  let line_body ty =
    let cs = tag_cons ty in
    let line i c =
      let ats = cval_arg_tys c in
      let k = length ats in
      let headless = cval_is_headless cs c in
      let rec paths j t =
        if j = k - 1 then [t]
        else mk_comb(`Cexp_fst`, t) :: paths (j + 1) (mk_comb(`Cexp_snd`, t)) in
      let ps = if k = 0 then []
               else paths 0 (if headless then v else mk_comb(`Cexp_snd`, v)) in
      let build = list_mk_comb(c, map2 (fun t p -> mk_comb(dec_var t, p)) ats ps) in
      let shape = if k = 0 then None
                  else Some((if headless then [] else [Some i]) @
                            replicate None (k - 1)) in
      (i, shape, build) in
    let lines = map2 line (0--(length cs - 1)) cs in
    let recursive (_,_,b) = exists (fun x -> vfree_in x b) xvars in
    let lines1 = filter recursive lines and lines2 = filter (not o recursive) lines in
    let rec weaken l = match l with
        [] -> false, []
      | x::rest ->
          let marked, rest' = weaken rest in
          if marked then (true, x :: rest') else
          (match x with
             (i, Some ns, b) -> (true, (i, Some (map (K None) ns), b) :: rest')
           | _ -> (false, x :: rest')) in
    let lines = snd(weaken (lines1 @ lines2)) in
    let test (i, shape, _) =
      match shape with
        None -> mk_eq(v, mk_comb(`Cexp_num`, mk_small_numeral i))
      | Some ns ->
          let opt s = match s with
              None -> `NONE:num option`
            | Some j -> mk_comb(`SOME:num->num option`, mk_small_numeral j) in
          mk_comb(mk_comb(`cval_has_shape`, mk_list(map opt ns, `:num option`)), v) in
    let final_arb = lines2 = [] || fst(dest_type ty) = "sum" in
    let rec body l =
      match l with
        [] -> failwith "cval_define_from_to: a type without constructors"
      | [x] ->
          let (_,_,b) = x in
          if final_arb then mk_cond(test x, b, mk_const("ARB",[type_of b, `:A`]))
          else b
      | x::rest -> let (_,_,b) = x in mk_cond(test x, b, body rest) in
    body lines in
  let bodies = map line_body tys in
  (* The auxiliary types whose decoders are their operators' (HOL4's        *)
  (* simp_one): those whose equation is the operator's, instantiated.       *)
  let elim = filter (fun ty -> aconv (line_body ty) (op_body ty)) aux in
  (* pure_prove_recursive_function_exists (define.ml) takes one function:    *)
  (* the family's decoders are defined as one function                       *)
  (* g : num -> cval -> S, S the sum of the family's types, g j v the j-th   *)
  (* decoder's value under its injection; the decoders are its components.   *)
  let nf = length tys in
  let rec sum_ty l = match l with
      [t] -> t | t::r -> mk_type("sum",[t; sum_ty r]) | [] -> failwith "sum_ty" in
  let sty = sum_ty tys in
  let rec inj j l x = match l with
      [_] -> x
    | t::r -> if j = 0 then mk_comb(mk_const("INL",[t,`:A`; sum_ty r,`:B`]), x)
              else mk_comb(mk_const("INR",[t,`:A`; sum_ty r,`:B`]), inj (j - 1) r x)
    | [] -> failwith "inj" in
  let rec proj j l tm = match l with
      [_] -> tm
    | t::r -> if j = 0 then mk_comb(mk_const("OUTL",[t,`:A`; sum_ty r,`:B`]), tm)
              else proj (j - 1) r (mk_comb(mk_const("OUTR",[t,`:A`; sum_ty r,`:B`]), tm))
    | [] -> failwith "proj" in
  let rec depth j l = match l with
      _::r -> if r = [] then 0 else if j = 0 then 1 else 1 + depth (j - 1) r
    | [] -> 0 in
  let rec inj_leaves j tm =
    if is_cond tm then let g, (a, b) = dest_cond tm in
                       mk_cond(g, inj_leaves j a, inj_leaves j b)
    else inj j tys tm in
  let gv = mk_var("g", mk_fun_ty `:num` (mk_fun_ty `:cval` sty)) in
  let kv = mk_var("k", `:num`) and wv = mk_var("w", `:cval`) in
  let gcall j t = proj j tys (list_mk_comb(gv, [mk_small_numeral j; t])) in
  let beta tm = rhs(concl(TOP_DEPTH_CONV BETA_CONV tm)) in
  let gbodies = map (fun b ->
      beta (subst (map2 (fun j x -> mk_abs(wv, gcall j wv), x) (0--(nf - 1)) xvars) b))
    bodies in
  let rec select j l = match l with
      [b] -> inj_leaves j b
    | b::r -> mk_cond(mk_eq(kv, mk_small_numeral j), inj_leaves j b, select (j + 1) r)
    | [] -> failwith "select" in
  let gass = list_mk_forall([kv; v], mk_eq(list_mk_comb(gv, [kv; v]), select 0 gbodies)) in
  let gth0 = pure_prove_recursive_function_exists (mk_exists(gv, gass)) in
  let gth = match hyp gth0 with
      [] -> gth0
    | [w] -> PROVE_HYP (step "termination of the decoders" w cval_to_wf_tac) gth0
    | _ -> failwith "cval_define_from_to: unexpected hypotheses" in
  let comp_eq j =
    let goal = mk_forall(v, mk_eq(gcall j v, el j gbodies)) in
    UNDISCH(step "a decoder as a component" (mk_imp(gass, goal))
      (DISCH_THEN(fun a -> GEN_TAC THEN
         GEN_REWRITE_TAC (LAND_CONV o funpow (depth j tys) RAND_CONV) [a]) THEN
       REWRITE_TAC[ARITH_EQ] THEN
       REPEAT(COND_CASES_TAC THEN REWRITE_TAC[]) THEN REWRITE_TAC[OUTL; OUTR])) in
  let comp_eqs = map comp_eq (0--(nf - 1)) in
  let ex_goal = list_mk_exists(xvars, list_mk_conj(map2 (fun x b ->
                  mk_forall(v, mk_eq(mk_comb(x, v), b))) xvars bodies)) in
  let ex_th = CHOOSE (gv, gth) (UNDISCH(step "existence of the decoders"
    (mk_imp(gass, ex_goal))
    (DISCH_TAC THEN
     MAP_EVERY (fun j -> EXISTS_TAC(mk_abs(v, gcall j v))) (0--(nf - 1)) THEN
     CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
     REPEAT CONJ_TAC THEN FIRST(map MATCH_ACCEPT_TAC comp_eqs)))) in
  let ex_th = if decs = [] then ex_th
              else CONV_RULE SKOLEM_CONV (GENL decs ex_th) in
  let to_names = map (fun ty ->
      if mem ty own then "cval_to_" ^ fst(dest_type ty)
      else "cval_to_" ^ first_name ^ "_aux" ^ string_of_int (index ty aux)) tys in
  let spec = new_specification to_names ex_th in
  let eqs = map (GENL decs) (CONJUNCTS(SPECL decs spec)) in
  let eq_of ty = el (index ty tys) eqs in
  let cdec ty = rator(lhs(snd(dest_forall(concl(SPECL decs (eq_of ty)))))) in
  (* The decoder of a family type over the defined constants. *)
  let rec dec_c ty =
    if mem ty elim then op_inst dec_c ty
    else if mem ty tys then cdec ty
    else dec_std ty in
  (* Those auxiliary decoders are the instances of their operators', by     *)
  (* induction on the size of the argument.                                 *)
  let aux_eqs =
    if elim = [] then [] else
    let auxcs = map (fun ty -> fst(strip_comb(cdec ty))) elim in
    let goal = mk_forall(v, list_mk_conj(map (fun ty ->
                 mk_eq(mk_comb(cdec ty, v), mk_comb(dec_c ty, v))) elim)) in
    let th = step "the auxiliary decoders as instances" goal
     (MATCH_MP_TAC CVAL_SIZE_IND THEN X_GEN_TAC v THEN DISCH_TAC THEN
      REPEAT CONJ_TAC THEN
      W(fun (_,w) ->
          let ty = type_of(lhs w) in
          let eq, _, _, _, _ = op_parts ty in
          GEN_REWRITE_TAC LAND_CONV [eq_of ty] THEN
          GEN_REWRITE_TAC RAND_CONV [eq]) THEN
      REPEAT(COND_CASES_TAC THEN REWRITE_TAC[]) THEN cval_to_aux_leaf_tac auxcs) in
    map (GENL (decs @ [v])) (CONJUNCTS(SPEC v th)) in
  let own_eq ty = PURE_REWRITE_RULE aux_eqs (eq_of ty) in
  let kept_eqs = map own_eq (subtract aux elim) in
  cval_to_add kept_eqs;
  (* to (from x) = x for the family, by its induction (HOL4's from_to_thm). *)
  let arg_fts = mapfilter (fun ty ->
      if mem ty tys then fail() else
      REWRITE_RULE[cval_from_to_def]
        (itlist PROVE_HYP assums (cval_from_to_for ty))) arg_tys in
  let ft_goal = list_mk_conj(map (fun ty ->
      let x = mk_var("x", ty) in
      mk_forall(x, mk_eq(mk_comb(dec_c ty, mk_comb(std ty, x)), x))) ind_tys) in
  let op_eqs = map (fun ty -> let eq, _, _, _, _ = op_parts ty in eq) elim in
  let fts = CONJUNCTS(UNDISCH_ALL(step "to (from x) = x"
    (itlist (curry mk_imp) ants ft_goal)
    (REPEAT DISCH_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[cval_from_to_def]) THEN
     MATCH_MP_TAC ind THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
     REWRITE_TAC(own_defs @ op_defs) THEN
     ONCE_REWRITE_TAC(map own_eq own @ kept_eqs @ op_eqs) THEN
     REWRITE_TAC[cval_has_shape_def; cexp_fst_def; cexp_snd_def; CVAL_INJ;
                 CVAL_DISTINCT; ARITH_EQ] THEN
     ASM_REWRITE_TAC arg_fts))) in
  map2 (fun ty fd ->
    let from_f = capp ty and to_f = cdec ty in
    let ft = el (index ty ind_tys) fts in
    let th = EQ_MP (SYM(REWRITE_CONV[cval_from_to_def]
                          (list_mk_icomb "cval_from_to" [from_f; to_f]))) ft in
    fst(dest_type ty), fd, own_eq ty,
    (if ants = [] then th else
     let a = list_mk_conj ants in
     DISCH a (itlist PROVE_HYP (CONJUNCTS(ASSUME a)) th)), ty, cons_of ty, encs,
    mk_mconst(fname ty, fty ty))
  own own_defs;;

let cval_define_family n =
  try cval_define_family_ign [] n
  with Cval_unused_tyvars ign -> cval_define_family_ign ign n;;

(* ------------------------------------------------------------------------- *)
(* The case constant and its rep theorem (HOL4's cv_rep_case_for).          *)
(* ------------------------------------------------------------------------- *)

(* The result type Z, primed while it is a type variable of the datatype     *)
(* (as range_tyvar in ind_types.ml).                                         *)
let cval_define_case n gen_ty cs rth =
  let tvs = tyvars gen_ty in
  let rec fresh s = if mem (mk_vartype s) tvs then fresh (s ^ "'") else mk_vartype s in
  let rty = fresh "Z" in
  let gs = map (fun (i,c) -> mk_var("g" ^ string_of_int i,
                 itlist mk_fun_ty (cval_arg_tys c) rty))
               (zip (0--(length cs - 1)) cs) in
  let case_name = "cval_case_" ^ n in
  let case_v = mk_var(case_name, itlist (mk_fun_ty o type_of) gs
                                   (mk_fun_ty gen_ty rty)) in
  let clause (g,c) =
    let tys = cval_arg_tys c in
    let args = map (fun (k,ty) -> mk_var("a" ^ string_of_int k, ty))
                   (zip (0--(length tys - 1)) tys) in
    list_mk_forall(args, mk_eq(mk_comb(list_mk_comb(case_v, gs),
                                       list_mk_comb(c, args)),
                               list_mk_comb(g, args))) in
  new_recursive_definition rth (list_mk_conj(map clause (zip gs cs)));;

let cval_case_rep n from_def case_def gen_ty cs encs from_c =
  let rty = type_of(rhs(snd(strip_forall(hd(conjuncts(concl case_def)))))) in
  let ret_from = mk_var("f_ret", mk_fun_ty rty `:cval`) in
  let cv = mk_var("cv", `:cval`) and p = mk_var("p", bool_ty) in
  let xv = mk_var("x", gen_ty) in
  let from_f = list_mk_comb(from_c, encs) in
  let case_c = repeat rator (lhs(snd(strip_forall(hd(conjuncts
                 (concl case_def)))))) in
  let gs = snd(strip_comb(rator(lhs(snd(strip_forall(hd(conjuncts
                 (concl case_def)))))))) in
  let nums = filter (fun c -> cval_arg_tys c = []) cs in
  let tag c = index c cs in
  (* the cv term of constructor c's branch: c_cv applied to the paths of its *)
  (* arguments in the encoding *)
  let branch c =
    let tys = cval_arg_tys c in
    let cvv = mk_var(fst(dest_const c) ^ "_cv",
                     itlist (fun _ t -> mk_fun_ty `:cval` t) tys `:cval`) in
    let n = length tys in
    let base = if cval_is_headless cs c then cv
               else mk_comb(`Cexp_snd`, cv) in
    let rec paths k t =
      if k = n - 1 then [t]
      else mk_comb(`Cexp_fst`, t) :: paths (k + 1) (mk_comb(`Cexp_snd`, t)) in
    let ps = if n = 0 then [] else paths 0 base in
    cvv, list_mk_comb(cvv, ps) in
  let mk_if c a b = list_mk_comb(`Cexp_if`, [c; a; b]) in
  let rec tree t xs =
    match xs with
      [] -> `Cexp_num 0`
    | [(x,_)] -> x
    | _ -> let k = length xs / 2 in
           let xs1,xs2 = chop_list k xs in
           mk_if (list_mk_comb(`Cexp_less`,
                    [mk_comb(`Cexp_num`, mk_small_numeral(snd(last xs1))); t]))
                 (tree t xs2) (tree t xs1) in
  let pairs = filter (fun c -> cval_arg_tys c <> []) cs in
  let fix_zero_tag (t, k) =
    if k <> 0 || nums <> [] then (t, k)
    else (mk_if (mk_comb(`Cexp_ispair`, cv)) t `Cexp_num 0`, k) in
  let pair_brs = map (fun c -> fix_zero_tag(snd(branch c), tag c)) pairs in
  let ns = tree cv (map (fun c -> snd(branch c), tag c) nums) in
  let ps = tree (mk_comb(`Cexp_fst`, cv)) pair_brs in
  let cv_tm = if nums = [] then ps else if pairs = [] then ns
              else mk_if (mk_comb(`Cexp_ispair`, cv)) ps ns in
  let line (g,c) =
    let tys = cval_arg_tys c in
    let args = map (fun (k,ty) -> mk_var("a" ^ string_of_int k, ty))
                   (zip (0--(length tys - 1)) tys) in
    let name = fst(dest_const c) in
    let pre = list_mk_comb(mk_var(name ^ "_pre",
                 itlist mk_fun_ty tys bool_ty), args) in
    let cvv = fst(branch c) in
    let cva = list_mk_comb(cvv, map (fun a -> mk_comb(cval_from_for
                                                 (type_of a), a)) args) in
    let assum = list_mk_forall(args, mk_cval_rep pre cva ret_from
                                       (list_mk_comb(g, args))) in
    let pre_part = list_mk_forall(args, mk_imp(mk_eq(xv, list_mk_comb(c,args)),
                                               pre)) in
    assum, pre_part in
  let ws = map line (zip gs cs) in
  let a = mk_cval_rep p cv from_f xv in
  let goal = mk_forall(xv, mk_imp(list_mk_conj(a :: map fst ws),
               mk_cval_rep (list_mk_conj(p :: map snd ws)) cv_tm ret_from
                 (mk_comb(list_mk_comb(case_c, gs), xv)))) in
  prove(goal,
    GEN_TAC THEN STRUCT_CASES_TAC(cval_cases_spec n xv) THEN
    REWRITE_TAC([cval_rep_def; case_def] @
                cval_injectivity n @ cval_distinctness n) THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o C MP (ASSUME p)) THEN
    REWRITE_TAC[from_def; cexp_ispair_def; cexp_fst_def; cexp_snd_def;
                CVAL_IF; CVAL_LESS; CVAL_C2B_B2C; CVAL_C2B] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The entry point.                                                          *)
(* ------------------------------------------------------------------------- *)

let cval_define_from_to ty =
  let n = fst(dest_type ty) in
  if mem n cval_builtin_types || can (assoc n) !cval_datatypes then () else
  if not (can (assoc n) !inductive_type_store) then
    failwith ("cval_define_from_to: " ^ string_of_type ty ^
              " was not made by define_type; register an encoding with " ^
              "cval_from_to_add") else
  let fam = cval_define_family n in
  do_list (fun (m,_,_,from_to,_,_,_,_) -> cval_from_to_add m from_to) fam;
  do_list (fun (m, from_def, to_def, from_to, gen_ty, cs, encs, from_c) ->
    let _,_,rth = cval_constructors m in
    let case_def = cval_define_case m gen_ty cs rth in
    let case_rep = cval_case_rep m from_def case_def gen_ty cs encs from_c in
    cval_rep_add ("cval_rep_" ^ m ^ "_constructors") from_def;
    cval_rep_add ("cval_rep_" ^ m ^ "_case") case_rep;
    cval_from_clauses := from_def :: !cval_from_clauses;
    cval_to_add [to_def];
    cval_datatypes := (m, (from_def, to_def, from_to, case_def)) ::
                      !cval_datatypes;
    cval_print Cval_verbose ("Finished to/from for " ^ m ^ "\n\n");
    cval_print_thm Cval_verbose to_def;
    cval_print Cval_verbose "\n\n") fam;;

let cval_is_constructor tm =
  match tm with
    Const(c,ty) ->
      let rty = snd(splitlist dest_fun_ty ty) in
      (try let n = fst(dest_type rty) in
           not(mem n cval_builtin_types) &&
           can (assoc n) !inductive_type_store &&
           let _,cs,_ = cval_constructors n in
           exists (fun c' -> fst(dest_const c') = c) cs
       with Failure _ -> false)
  | _ -> false;;

let cval_is_case tm =
  match strip_comb tm with
    Const(c,_), args when args <> [] ->
      (try let n = fst(dest_type(type_of(last args))) in
           c = "cval_case_" ^ n
       with Failure _ -> false)
  | _ -> false;;

cval_define_from_to_hook := cval_define_from_to;;
cval_is_constructor_hook := cval_is_constructor;;
cval_is_case_hook := cval_is_case;;

(* ------------------------------------------------------------------------- *)
(* Case constants of list, option, sum and prod, from their encodings in     *)
(* candle/cval/cval_type.ml (which follow the datatype encoding above).      *)
(* ------------------------------------------------------------------------- *)

let cval_builtin_case n from_def =
  let gen_ty, cs, rth = cval_constructors n in
  let encs = map (fun v -> mk_var("f_" ^ dest_vartype v, mk_fun_ty v `:cval`))
                 (snd(dest_type gen_ty)) in
  let from_c = fst(strip_comb(rator(lhs(snd(strip_forall
                 (hd(conjuncts(concl from_def)))))))) in
  let case_def = cval_define_case n gen_ty cs rth in
  let case_rep = cval_case_rep n from_def case_def gen_ty cs encs from_c in
  cval_rep_add ("cval_rep_" ^ n ^ "_case") case_rep;
  case_def;;

let cval_case_list_def = cval_builtin_case "list" cval_from_list_def;;
let cval_case_option_def = cval_builtin_case "option" cval_from_option_def;;
let cval_case_sum_def = cval_builtin_case "sum" cval_from_sum_def;;
let cval_case_prod_def = cval_builtin_case "prod" CVAL_FROM_PAIR;;

(* A character literal ASCII b7 .. b0, its code computed from the bits. *)
let CVAL_FROM_ASCII = prove
 (`!b7 b6 b5 b4 b3 b2 b1 b0.
     cval_from_char (ASCII b7 b6 b5 b4 b3 b2 b1 b0) =
     Cexp_add (Cexp_mul (Cexp_num 128) (cval_b2c b7))
     (Cexp_add (Cexp_mul (Cexp_num 64) (cval_b2c b6))
     (Cexp_add (Cexp_mul (Cexp_num 32) (cval_b2c b5))
     (Cexp_add (Cexp_mul (Cexp_num 16) (cval_b2c b4))
     (Cexp_add (Cexp_mul (Cexp_num 8) (cval_b2c b3))
     (Cexp_add (Cexp_mul (Cexp_num 4) (cval_b2c b2))
     (Cexp_add (Cexp_mul (Cexp_num 2) (cval_b2c b1)) (cval_b2c b0)))))))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cval_from_char_def; cval_char_code_def; CVAL_OPS_C2N;
              cval_b2c_def; cval_c2n_def; CVAL_INJ] THEN
  MAP_EVERY BOOL_CASES_TAC [`b7:bool`; `b6:bool`; `b5:bool`; `b4:bool`;
                            `b3:bool`; `b2:bool`; `b1:bool`; `b0:bool`] THEN
  REWRITE_TAC[cval_c2n_def] THEN CONV_TAC NUM_REDUCE_CONV);;

do_list (uncurry cval_rep_add)
  ["cval_rep_list_constructors", cval_from_list_def;
   "cval_rep_option_constructors", cval_from_option_def;
   "cval_rep_sum_constructors", cval_from_sum_def;
   "cval_rep_prod_constructors", CVAL_FROM_PAIR;
   "cval_rep_unit_constructors", cval_from_unit_def;
   "cval_rep_char_constructor", CVAL_FROM_ASCII];;
