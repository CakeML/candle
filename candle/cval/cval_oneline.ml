(* ========================================================================= *)
(* The cval translator, part 7: definitions by patterns in one-line form.    *)
(*                                                                           *)
(* cval_oneline th turns a definition by clauses f p1 .. pn = e, the         *)
(* patterns built from variables and constructors (of define_type types, of  *)
(* list, option, sum and pairs, and 0, SUC and numerals for num), into       *)
(*                                                                           *)
(*   |- !x1 .. xn. f x1 .. xn = t                                            *)
(*                                                                           *)
(* t a tree of case constants cval_case_<ty> (scrutinee last) that tries the *)
(* clauses in order; a case no clause covers gives cval_unspec (f ..)        *)
(* (HOL4's DefnBase.one_line_ify). A theorem that is one equation with only  *)
(* variables as arguments is returned as it is.                              *)
(* ========================================================================= *)

needs "candle/cval/cval_datatype.ml";;

(* The constructors of ty (at ty) with their keys, and its case constant. *)
let cval_case_info ty =
  let n = fst(dest_type ty) in
  if n = "num" then ["0", `0`; "SUC", `SUC`], "cval_case_num" else
  ((if not (mem n ["list"; "option"; "sum"; "prod"])
    then cval_define_from_to ty);
   let gen_ty, cs, _ = cval_constructors n in
   let i = type_match gen_ty ty [] in
   map (fun c -> fst(dest_const c), inst i c) cs, "cval_case_" ^ n);;

(* A pattern's constructor key and arguments; None for a variable. *)
let cval_pat_head p =
  if is_var p then None
  else if type_of p = `:num` && is_numeral p then
    let n = dest_numeral p in
    if n =/ num 0 then Some("0", []) else Some("SUC", [mk_numeral(n -/ num 1)])
  else
    let c, args = strip_comb p in
    if is_const c then Some(fst(dest_const c), args)
    else failwith ("cval_oneline: unsupported pattern " ^ string_of_term p);;

(* Numerals and p + k (k a numeral) in patterns as SUC (.. (SUC p)). *)
let rec cval_num_pat_conv tm =
  if type_of tm = `:num` && is_numeral tm && dest_numeral tm >/ num 0 then
    (num_CONV THENC RAND_CONV cval_num_pat_conv) tm
  else if is_comb tm && is_comb(rator tm) &&
          rator(rator tm) = `(+):num->num->num` && is_numeral(rand tm) then
    let a, k = lhand tm, dest_numeral(rand tm) in
    if k =/ num 0 then GEN_REWRITE_CONV I [CONJUNCT1(CONJUNCT2 ADD_CLAUSES)] tm
    else
      let th = ARITH_RULE(mk_eq(tm, mk_comb(`SUC`,
                 mk_binop `(+):num->num->num` a (mk_numeral(k -/ num 1))))) in
      (K th THENC RAND_CONV cval_num_pat_conv) tm
  else SUB_CONV cval_num_pat_conv tm;;

let cval_norm_clauses th =
  end_itlist CONJ
    (map (GEN_ALL o CONV_RULE (LAND_CONV cval_num_pat_conv) o SPEC_ALL)
         (CONJUNCTS th));;

let cval_case_defs () =
  [cval_case_num_def; cval_case_list_def; cval_case_option_def;
   cval_case_sum_def; cval_case_prod_def] @
  map (fun (_,(_,_,_,c)) -> c) !cval_datatypes;;

(* Variables of types tys, named base, base', .., their names distinct from *)
(* each other and from the names of the variables in avoid.                *)
let cval_fresh_vars base tys avoid =
  let rec name n used = if mem n used then name (n ^ "'") used else n in
  let used0 = map (fst o dest_var) avoid in
  rev(snd(itlist (fun ty (used, acc) ->
            let n = name base used in n::used, mk_var(n, ty)::acc)
          (rev tys) (used0, [])));;

(* First-match compilation of rows (patterns over vars, guard, right-hand   *)
(* side) into a tree of case constants; ctx is the term being defined,      *)
(* instantiated along the tree, and fallback ctx the value where no row     *)
(* matches. A guarded row g -> r gives if g then r else (the rows after).   *)
let rec cval_pat_compile fallback vars rows ctx avoid =
  match rows with
    [] -> fallback ctx
  | (pats, g, r)::rest when forall is_var pats ->
      let s = zip vars pats in
      (match g with
         None -> vsubst s r
       | Some g -> mk_cond(vsubst s g, vsubst s r,
                           cval_pat_compile fallback vars rest ctx avoid))
  | (pats, _, _)::_ ->
      let j = index (find (not o is_var) pats) pats in
      let x = el j vars in
      let cs, cname = cval_case_info (type_of x) in
      let keys = map fst cs in
      let branch (key, c) =
        let tys = if key = "0" then [] else fst(splitlist dest_fun_ty (type_of c)) in
        let avs = cval_fresh_vars "a" tys avoid in
        let capp = if key = "0" then c else list_mk_comb(c, avs) in
        let row (pats, g, r) =
          let before, rest = chop_list j pats in
          let p, after = hd rest, tl rest in
          match cval_pat_head p with
            None -> before @ avs @ after,
                    (match g with None -> None | Some g -> Some(vsubst [capp, p] g)),
                    vsubst [capp, p] r
          | Some(k, ps) ->
              if not (mem k keys) then
                failwith ("cval_oneline: unsupported pattern " ^ string_of_term p)
              else if k = key then before @ ps @ after, g, r
              else fail() in
        let rows' = mapfilter row rows in
        let vbefore, vrest = chop_list j vars in
        let vars' = vbefore @ avs @ tl vrest in
        let body = cval_pat_compile fallback vars' rows' (vsubst [capp, x] ctx)
                     (avs @ avoid) in
        list_mk_abs(avs, body) in
      list_mk_icomb cname (map branch cs @ [x]);;

let cval_oneline_term clauses =
  let eqs = map (snd o strip_forall) clauses in
  let l0 = lhs(hd eqs) in
  let f, args0 = strip_comb l0 in
  let avoid0 = itlist (union o variables) eqs [] in
  let xs = cval_fresh_vars "x" (map type_of args0) avoid0 in
  let rows = map (fun e -> snd(strip_comb(lhs e)), None, rhs e) eqs in
  let unspec l = mk_icomb(mk_const("cval_unspec", []), l) in
  let t = cval_pat_compile unspec xs rows (list_mk_comb(f, xs)) (xs @ avoid0) in
  list_mk_forall(xs, mk_eq(list_mk_comb(f, xs), t));;

(* Proves lhs = tree, tree from cval_pat_compile: split on the scrutinees of *)
(* the tree's case constants, reduce, then leaf.                            *)
let cval_split_tac leaf =
  let case_defs = cval_case_defs () in
  let is_case_on_var t =
    let h, args = strip_comb t in
    is_const h && args <> [] && is_var (last args) &&
    (let n = fst(dest_const h) in
     String.length n > 10 && String.sub n 0 10 = "cval_case_") in
  let reduce = CONV_TAC(RAND_CONV(TOP_DEPTH_CONV
                 (GEN_REWRITE_CONV I case_defs ORELSEC BETA_CONV))) in
  let rec split (asl, w) =
    (match (try Some(find_term is_case_on_var (rhs w)) with Failure _ -> None) with
       Some t ->
         let v = last(snd(strip_comb t)) in
         STRUCT_CASES_TAC(cval_cases_spec (fst(dest_type(type_of v))) v) THEN
         reduce THEN split
     | None -> leaf) (asl, w) in
  split;;

let cval_oneline th =
  let clauses = conjuncts(concl th) in
  let eqs = map (snd o strip_forall) clauses in
  if length eqs = 1 && forall is_var (snd(strip_comb(lhs(hd eqs)))) &&
     let args = snd(strip_comb(lhs(hd eqs))) in
     length (setify args) = length args
  then th else
  let th = cval_norm_clauses th in
  let clauses = conjuncts(concl th) in
  let goal = cval_oneline_term clauses in
  let leaf = (GEN_REWRITE_TAC LAND_CONV (CONJUNCTS th) THEN REWRITE_TAC[])
             ORELSE REWRITE_TAC[cval_unspec_def] in
  prove(goal, REPEAT GEN_TAC THEN cval_split_tac leaf);;

(* ------------------------------------------------------------------------- *)
(* match and function (_MATCH, _FUNCTION) as trees of case constants: a     *)
(* match falling through is @x. F, as in HOL Light.                         *)
(* ------------------------------------------------------------------------- *)

let cval_match_rows r =
  let rec seq r =
    match r with
      Comb(Comb(Const("_SEQPATTERN",_), r1), r2) -> r1 :: seq r2
    | _ -> [r] in
  let row ri =
    let z, b = dest_abs ri in
    let x, b = dest_abs b in
    let _, core = strip_exists b in
    let geq_l t = lhand t in
    match strip_comb core with
      Const("_UNGUARDED_PATTERN",_), [p; t] -> geq_l p, None, geq_l t
    | Const("_GUARDED_PATTERN",_), [p; g; t] -> geq_l p, Some g, geq_l t
    | _ -> failwith "cval_match_rows: not a pattern" in
  map row (seq r);;

let cval_match_tree y r =
  let rows = map (fun (p, g, t) -> [p], g, t) (cval_match_rows r) in
  let ty = fst(dest_fun_ty(snd(dest_fun_ty(type_of r)))) in
  let arb = mk_select(mk_var("x", ty), `F`) in
  cval_pat_compile (K arb) [y] rows y (y :: variables r);;

(* What MATCH_CONV leaves of a matching guarded row. *)
let CVAL_MATCH_GUARD = prove
 (`!a (P:A->bool) b.
     (if ?!x. x = a /\ P x then (@x. x = a /\ P x) else b) =
     (if P a then a else b)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `(P:A->bool) a` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `?!x. x = a /\ (P:A->bool) x` (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[EXISTS_UNIQUE_THM] THEN ASM_MESON_TAC[];
      MATCH_MP_TAC SELECT_UNIQUE THEN ASM_MESON_TAC[]];
    SUBGOAL_THEN `~(?!x. x = a /\ (P:A->bool) x)` (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN ASM_MESON_TAC[]]);;

(* k = SUC n and SUC n = k, k a nonzero numeral, as SUC (k - 1) = SUC n. *)
let cval_suc_eq_conv t =
  let l, r = dest_eq t in
  let is_suc x = is_comb x && rator x = `SUC` in
  let pos x = is_numeral x && dest_numeral x >/ num 0 in
  if pos l && is_suc r then LAND_CONV num_CONV t
  else if pos r && is_suc l then RAND_CONV num_CONV t
  else failwith "cval_suc_eq_conv";;

(* At a leaf the scrutinee is a constructor term: the match reduces by      *)
(* MATCH_CONV, numeral patterns by SUC_INJ, a fall-through by COND_ID,      *)
(* guards by CVAL_MATCH_GUARD and cases.                                     *)
let cval_match_leaf_tac =
  REPEAT(CHANGED_TAC(CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
                     REWRITE_TAC[COND_ID; SUC_INJ; NOT_SUC; CVAL_MATCH_GUARD] THEN
                     CONV_TAC(DEPTH_CONV cval_suc_eq_conv))) THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

(* |- _MATCH e r = tree[e] *)
let cval_match_conv tm =
  match tm with
    Comb(Comb(Const("_MATCH",_), e), r) ->
      let y = hd(cval_fresh_vars "y" [type_of e] (variables tm)) in
      let goal = mk_eq(mk_comb(mk_comb(rator(rator tm), y), r), cval_match_tree y r) in
      INST [e, y] (prove(goal, cval_split_tac cval_match_leaf_tac))
  | _ -> failwith "cval_match_conv";;

(* From th: |- f y = t, |- f = \y. t. *)
let cval_abs_eq f y th =
  let abs = mk_abs(y, rhs(concl th)) in
  EQ_MP (SYM(ISPECL [f; abs] FUN_EQ_THM))
        (GEN y (TRANS th (SYM(BETA_CONV(mk_comb(abs, y))))));;

(* |- _FUNCTION r = \y. tree[y] *)
let cval_function_conv tm =
  match tm with
    Comb(Const("_FUNCTION",_), r) ->
      let y = hd(cval_fresh_vars "y" [fst(dest_fun_ty(type_of tm))] (variables tm)) in
      let goal = mk_eq(mk_comb(tm, y), cval_match_tree y r) in
      cval_abs_eq tm y (prove(goal, cval_split_tac cval_match_leaf_tac))
  | _ -> failwith "cval_function_conv";;

(* |- GABS g = \p. t[FST p, ..], for a paired abstraction \(a,..). t. *)
let cval_gabs_conv tm =
  match tm with
    Comb(Const("GABS",_), g) ->
      let _, core = strip_forall(body g) in
      let pat = rand(lhand core) in
      let rec tuple pat p =
        if is_pair pat then
          let a, b = dest_pair pat in
          mk_pair(tuple a (mk_icomb(mk_const("FST",[]), p)),
                  tuple b (mk_icomb(mk_const("SND",[]), p)))
        else if is_var pat then p
        else failwith "cval_gabs_conv: not a paired abstraction" in
      let y = hd(cval_fresh_vars "p" [type_of pat] (variables tm)) in
      let ty = tuple pat y in
      let pth = prove(mk_eq(y, ty), REWRITE_TAC[PAIR]) in
      let th = (RAND_CONV (K pth) THENC GEN_BETA_CONV) (mk_comb(tm, y)) in
      cval_abs_eq tm y th
  | _ -> failwith "cval_gabs_conv";;

(* HOL Light's parallel let, let x1 = a1 and .. and xn = an in b, is         *)
(* LET (\x1 .. xn. b) a1 .. an.  |- LET (\x1 .. xn. b) a1 .. an =            *)
(* LET (\x1. .. LET (\xn. b) an ..) a1, each xi renamed apart from the free  *)
(* variables of the later definientia, which it now encloses.               *)
let cval_let_and_conv tm =
  match strip_comb tm with
    Const("LET",_), f :: (_ :: _ :: _ as args) ->
      let rec binders k t =
        if k = 0 then [], t else
        let x, t' = dest_abs t in
        let xs, b = binders (k - 1) t' in x :: xs, b in
      let xs, b = binders (length args) f in
      let avoid = itlist (union o frees) (f :: args) [] in
      let rec rename xs later b used =
        match xs, later with
          x :: xs', _ :: later' ->
            if exists (vfree_in x) later' then
              let x' = variant (used @ avoid) x in
              let xs'', b' = rename xs' later' (vsubst [x', x] b) (x' :: used) in
              x' :: xs'', b'
            else
              let xs'', b' = rename xs' later' b used in x :: xs'', b'
        | _ -> xs, b in
      let xs', b' = rename xs args b xs in
      let let_tm x a body =
        mk_icomb(mk_icomb(mk_const("LET",[]), mk_abs(x, body)), a) in
      let rhs = itlist2 let_tm xs' args b' in
      let norm = PURE_REWRITE_CONV[LET_DEF] THENC TOP_DEPTH_CONV BETA_CONV in
      TRANS (norm tm) (SYM (norm rhs))
  | _ -> failwith "cval_let_and_conv";;

(* match, function, paired abstractions, parallel lets and LET_END in a     *)
(* term, compiled away (HOL4's fix_case_conv and fix_lam_pairs_conv in       *)
(* cv_rep_for).                                                              *)
let cval_preprocess_conv =
  TOP_DEPTH_CONV cval_let_and_conv THENC
  DEPTH_CONV (cval_match_conv ORELSEC cval_function_conv ORELSEC
              cval_gabs_conv ORELSEC REWR_CONV LET_END_DEF);;

let cval_oneline_match th =
  CONV_RULE cval_preprocess_conv (cval_oneline th);;

cval_oneline_hook := cval_oneline_match;;
cval_lam_pairs_hook := DEPTH_CONV cval_gabs_conv;;
cval_preprocess_hook := cval_preprocess_conv;;
