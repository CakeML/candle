(* ========================================================================= *)
(* The cval translator, part 3: representation theorems and their database. *)
(*                                                                           *)
(* cval_rep p cv f x says: under the precondition p, the encoding f of the   *)
(* HOL value x is the :cval term cv. The translator derives such a theorem   *)
(* for a term bottom-up (cval_tm_to_cv), from database entries of the form   *)
(*                                                                           *)
(*   cval_rep p1 cv1 f1 x1 /\ ... ==> cval_rep (p1 /\ ... /\ p) cv f (c x1 ..) *)
(*                                                                           *)
(* Adapted from HOL4's cv_repScript.sml, cv_miscLib.sml, cv_memLib.sml and   *)
(* cv_repLib.sml (src/num/theories/cv_compute/automation, BSD licence).      *)
(* ========================================================================= *)

needs "candle/cval/cval_type.ml";;

let cval_rep_def = new_definition
  `cval_rep p (cv:cval) (f:A->cval) x <=> (p ==> f x = cv)`;;

let CVAL_REP_TRIVIAL = prove
 (`!f:A->cval x. cval_rep T (f x) f x`,
  REWRITE_TAC[cval_rep_def]);;

let CVAL_REP_MOVE = prove
 (`!b p x f:A->cval z. (b ==> cval_rep p x f z) <=> cval_rep (b /\ p) x f z`,
  REWRITE_TAC[cval_rep_def; IMP_IMP]);;

let CVAL_REP_EVAL = prove
 (`!p y f:A->cval t x.
     cval_rep p y f x ==> cval_from_to f t ==> p ==> x = t y`,
  REWRITE_TAC[cval_rep_def; cval_from_to_def] THEN MESON_TAC[]);;

let CVAL_REP_ASSUM = prove
 (`!p cv (g:B->cval) a (f:A->cval) x.
     cval_rep p (cv (g a)) f x
     ==> !cv_a p_a. cval_rep p_a cv_a g a ==> cval_rep (p_a /\ p) (cv cv_a) f x`,
  REWRITE_TAC[cval_rep_def] THEN MESON_TAC[]);;

let CVAL_REP_IMP_COMM = TAUT `(b1 ==> b2 ==> c) <=> (b2 ==> b1 ==> c)`;;
let CVAL_REP_IMP_CANCEL = TAUT `(b ==> b ==> c) <=> (b ==> c)`;;

let CVAL_UNCURRY_PAIR_CASE = prove
 (`!f:A->B->C. UNCURRY f = \x. match x with (x,y) -> f x y`,
  GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; UNCURRY_DEF] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[]);;

let CVAL_IF_EQ_ZERO = prove
 (`!n x y:A. (if n = 0 then x else y) = (if 0 < n then y else x)`,
  REWRITE_TAC[LT_NZ] THEN MESON_TAC[]);;

let CVAL_LT_ZERO = prove
 (`!n. 0 < n <=> ~(n = 0)`,
  REWRITE_TAC[LT_NZ]);;

(* implies hides an implication from the simplification of preconditions.  *)
let cval_implies_def = new_definition
  `cval_implies x y <=> (x ==> y)`;;

(* ------------------------------------------------------------------------- *)
(* Syntax.                                                                   *)
(* ------------------------------------------------------------------------- *)

let cval_rep_tm = `cval_rep:bool->cval->(A->cval)->A->bool`;;

let is_cval_rep tm =
  try fst(dest_const(fst(strip_comb tm))) = "cval_rep" &&
      length(snd(strip_comb tm)) = 4
  with Failure _ -> false;;

let cval_rep_hol_tm tm = rand tm;;
let cval_rep_from tm = rand(rator tm);;
let cval_rep_cv_tm tm = rand(rator(rator tm));;
let cval_rep_pre tm = rand(rator(rator(rator tm)));;

let cval_rep_hol_tm_conv = RAND_CONV;;
let cval_rep_from_conv = RATOR_CONV o RAND_CONV;;
let cval_rep_cv_tm_conv = RATOR_CONV o RATOR_CONV o RAND_CONV;;
let cval_rep_pre_conv = RATOR_CONV o RATOR_CONV o RATOR_CONV o RAND_CONV;;

let mk_cval_rep p cv f x =
  list_mk_comb(inst [type_of x,`:A`] cval_rep_tm, [p; cv; f; x]);;

let rec cval_undisch_all th =
  if is_imp(concl th) then cval_undisch_all(UNDISCH th) else th;;

(* ------------------------------------------------------------------------- *)
(* The databases.                                                            *)
(*                                                                           *)
(* A rep entry: a name, the HOL term pattern it translates and its theorem.  *)
(* An entry translating a pattern that another entry already translates      *)
(* with a different theorem is an error: remove the old one first with       *)
(* cval_rep_delete.                                                          *)
(* ------------------------------------------------------------------------- *)

let cval_rep_db = ref ([] : (string * term * thm) list);;
let cval_pre_db = ref ([] : thm list);;
let cval_inline_db = ref ([] : thm list);;

(* Names for the cval variables standing for HOL variables vs: each one's   *)
(* own name, primed until it differs from the names before it. Distinct HOL  *)
(* variables may share a name at different types; their cval variables have  *)
(* one type and must not.                                                    *)
let cval_distinct_names vs =
  let rec go used vs =
    match vs with
      [] -> []
    | v :: rest ->
        let rec fresh n = if mem n used then fresh (n ^ "'") else n in
        let n = fresh (fst(dest_var v)) in
        n :: go (n :: used) rest in
  go [] vs;;

(* Turn |- pre ==> from (c x1 ..) = cv, or |- from (c x1 ..) = cv, into an  *)
(* entry: each variable xi that occurs in both sides is lifted to an         *)
(* assumption cval_rep p_xi cv_xi fi xi, where fi xi is its occurrence in cv. *)
let cval_formulate_rep th =
  let th = SPEC_ALL th in
  if is_cval_rep(concl(cval_undisch_all th)) then th else
  let th0 = if is_imp(concl th) then th else DISCH `T` th in
  let pre,eq = dest_imp(concl th0) in
  let l,r = dest_eq eq in
  let f = rator l and x = rand l in
  let th1 = EQ_MP (SYM(ISPECL [pre; f; x; r] cval_rep_def)) th0 in
  let cv_tm = r in
  let hol_vs = frees x in
  let joint = filter (fun v -> mem v hol_vs) (frees cv_tm) in
  let lift th1 (v, name) =
    let p = mk_var("p_" ^ name, bool_ty)
    and cv = mk_var("cv_" ^ name, `:cval`) in
    let c = cval_rep_cv_tm(concl th1) in
    let t = find_term (fun tm -> is_comb tm && rand tm = v &&
                                 type_of tm = `:cval`) c in
    let gv = genvar `:cval` in
    let abs = mk_abs(gv, subst [gv,t] c) in
    let th2 = CONV_RULE (cval_rep_cv_tm_conv
                (K(SYM(BETA_CONV(mk_comb(abs,t)))))) th1 in
    let th3 = UNDISCH(SPECL [cv; p] (MATCH_MP CVAL_REP_ASSUM th2)) in
    CONV_RULE (cval_rep_cv_tm_conv BETA_CONV) th3 in
  let th7 = itlist (fun vn th -> lift th vn)
                   (rev (zip joint (cval_distinct_names joint))) th1 in
  PURE_REWRITE_RULE [IMP_IMP; GSYM CONJ_ASSOC] (DISCH_ALL th7);;

let cval_rep_pattern th = rand(concl(cval_undisch_all th));;

let cval_same_pattern p1 p2 =
  can (term_match [] p1) p2 && can (term_match [] p2) p1;;

let cval_rep_add name th =
  let ths = map cval_formulate_rep (CONJUNCTS(SPEC_ALL th)) in
  let add (n,pat,th) es =
    (match filter (fun (n',p',th') -> n' <> n && cval_same_pattern pat p' &&
                                      not(aconv (concl th) (concl th'))) es with
       (n',_,_)::_ ->
         failwith ("cval_rep_add: " ^ n ^ " translates " ^ string_of_term pat ^
                   ", which " ^ n' ^ " already translates; remove it first " ^
                   "with cval_rep_delete \"" ^ n' ^ "\"")
     | [] -> ());
    (n,pat,th) :: es in
  let es = filter (fun (n,_,_) -> n <> name) !cval_rep_db in
  cval_rep_db := itlist add (map (fun th -> name, cval_rep_pattern th, th) ths) es;
  do_list (fun th -> cval_print Cval_verbose ("Able to translate: " ^
                                   string_of_term (cval_rep_pattern th) ^ "\n")) ths;;

(* Names of deleted entries: translating the function again defines new      *)
(* constants (candle/cval/cval_trans.ml, cval_fn_name).                      *)
let cval_rep_deleted = ref ([] : string list);;

let cval_rep_delete name =
  if not (exists (fun (n,_,_) -> n = name) !cval_rep_db)
  then failwith ("cval_rep_delete: no translation stored under " ^ name)
  else (cval_rep_db := filter (fun (n,_,_) -> n <> name) !cval_rep_db;
        cval_rep_deleted := insert name !cval_rep_deleted);;

let cval_pre_add th =
  cval_print Cval_verbose "\ncv_pre:\n\n";
  cval_print_thm Cval_verbose th;
  cval_print Cval_verbose "\n\n";
  cval_pre_db := th :: !cval_pre_db;;
let cval_inline_add th =
  cval_print Cval_verbose "\ncv_inline:\n\n";
  cval_print_thm Cval_verbose th;
  cval_print Cval_verbose "\n\n";
  cval_inline_db := th :: !cval_inline_db;;

(* ------------------------------------------------------------------------- *)
(* Deriving a rep theorem for a term (HOL4's tm_to_cv).                      *)
(* ------------------------------------------------------------------------- *)

exception Cval_needs_translation of term list * term;;

let pp_exn e =
  match e with
  | Cval_needs_translation(_, tm) ->
      Pretty_printer.app_block "Cval_needs_translation"
        [Pretty_printer.pp_string (string_of_term tm)]
  | _ -> pp_exn e;;

(* Recognisers of constructor and case constants;                           *)
(* candle/cval/cval_datatype.ml sets them.                                   *)
let cval_is_constructor_hook = ref (fun (tm:term) -> false);;
let cval_is_case_hook = ref (fun (tm:term) -> false);;

(* The entries of cval_rep_db that can match a term, in the database's order: *)
(* a pattern whose head is a constant matches only terms with that head, so  *)
(* the entries are indexed by it; those with another head go with every     *)
(* term. Rebuilt when cval_rep_db is replaced.                               *)
let cval_rep_index =
  ref (([] : (string * term * thm) list),
       (Hashtbl.create 1 : (string, int * term * thm) Hashtbl.t),
       ([] : (int * term * thm) list));;

let cval_rep_candidates tm =
  let db, tbl, others =
    let db, tbl, others = !cval_rep_index in
    if db == !cval_rep_db then db, tbl, others else
    let db = !cval_rep_db in
    let tbl = Hashtbl.create 64 and others = ref [] in
    let add (i, (_, p, th)) =
      let h = fst(strip_comb p) in
      if is_const h then Hashtbl.add tbl (fst(dest_const h)) (i, p, th)
      else others := (i, p, th) :: !others in
    do_list add (rev (zip (0--(length db - 1)) db));
    cval_rep_index := (db, tbl, !others);
    db, tbl, !others in
  let h = fst(strip_comb tm) in
  let same = if is_const h then Hashtbl.find_all tbl (fst(dest_const h))
             else [] in
  let rec merge xs ys =
    match xs, ys with
      [], l -> l
    | l, [] -> l
    | ((i,_,_) as x) :: xs', ((j,_,_) as y) :: ys' ->
        if i < j then x :: merge xs' ys else y :: merge xs ys' in
  map (fun (_, p, th) -> p, th) (merge same others);;

let cval_match_memory hyps tm =
  let try_entry (pat,th) =
    let i = term_match [] pat tm in
    let th1 = INSTANTIATE i th in
    let from_tm = cval_from_for (type_of tm) in
    let cur = cval_rep_from(concl(cval_undisch_all th1)) in
    INSTANTIATE (term_match [] cur from_tm) th1 in
  try Some(tryfind try_entry (hyps @ cval_rep_candidates tm))
  with Failure _ -> None;;

let cval_from_to_pat = `cval_from_to (f:A->cval) (t:cval->A)`;;
let is_cval_from_to tm = can (term_match [] cval_from_to_pat) tm;;

let rec cval_list_unbeta_conv xs =
  match xs with
    [] -> ALL_CONV
  | _ -> let ys,x = butlast xs, last xs in
         (fun tm -> let gv = genvar(type_of x) in
                    let abs = mk_abs(gv, subst [gv,x] tm) in
                    SYM(BETA_CONV(mk_comb(abs,x)))) THENC
         RATOR_CONV (cval_list_unbeta_conv ys);;

(* A failure inside cval_tm_to_cv, with the terms it occurred within and at; *)
(* raised and handled only there (HOL4's LocalException).                    *)
exception Cval_tm_to_cv_error of term list * term * exn;;

let cval_tm_to_cv hyps tm =
  let rec report_error stack tm e =
    match stack with
      [] -> cval_indent_print_term Cval_silent "Error occured at term:\n" "\n" tm;
            raise e
    | t::ts -> cval_indent_print_term Cval_silent "Error occured within:\n" "\n" t;
               report_error ts tm e in
  let rec tm_to_cv stack tm =
    try tm_to_cv_debug stack tm
    with Failure s -> raise (Cval_tm_to_cv_error(stack, tm, Failure s))
  and tm_to_cv_debug stack tm =
    if is_var tm || (is_numeral tm && type_of tm = `:num`) then
      ISPECL [cval_from_for (type_of tm); tm] CVAL_REP_TRIVIAL
    else match cval_match_memory hyps tm with
      Some th ->
        if not (is_imp(concl th)) then th else
        let th = CONV_RULE (RATOR_CONV(RAND_CONV(DEPTH_CONV BETA_CONV))) th in
        let l = fst(dest_imp(concl th)) in
        let inst_assum x =
          if not (is_forall x) then
            if is_cval_from_to x
            then cval_from_to_for (snd(dest_fun_ty(type_of(rand x))))
            else tm_to_cv (tm::stack) (rand x)
          else
            let vs,t = strip_forall x in
            let th1 = tm_to_cv (tm::stack) (rand t) in
            let args = snd(strip_comb(rand(rator(rator t)))) in
            let args = map rand args in
            let cv_args = map (fun a -> mk_comb(cval_from_for(type_of a),a))
                              args in
            let th2 = CONV_RULE
                        (cval_rep_cv_tm_conv (cval_list_unbeta_conv cv_args) THENC
                         cval_rep_pre_conv (cval_list_unbeta_conv args)) th1 in
            GENL vs th2 in
        let lemma = end_itlist CONJ (map inst_assum (conjuncts l)) in
        let i = term_match [] l (concl lemma) in
        let th0 = MP (INSTANTIATE i th) lemma in
        if is_imp(concl th0)
        then failwith ("cval_tm_to_cv: unexpected antecedent for " ^
                       string_of_term tm)
        else th0
    | None ->
        (* The encoding of ty is asked for, and tm tried again only if that *)
        (* added rep theorems.                                               *)
        let retry ty =
          let n = length !cval_rep_db in
          !cval_define_from_to_hook ty;
          if length !cval_rep_db > n then tm_to_cv stack tm
          else failwith ("cval_tm_to_cv: no rep theorem for " ^ string_of_term tm ^
                         ", although the encoding of " ^ string_of_type ty ^
                         " is defined") in
        if !cval_is_constructor_hook (fst(strip_comb tm)) then retry (type_of tm)
        else if !cval_is_case_hook tm then
          retry (type_of(hd(rev(snd(strip_comb tm)))))
        else raise (Cval_needs_translation(stack, tm)) in
  try tm_to_cv [] tm
  with Cval_tm_to_cv_error(stack, tm, e) -> report_error stack tm e;;
