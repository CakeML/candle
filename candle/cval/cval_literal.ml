(* ========================================================================= *)
(* The cval translator: data given as :cval literals.                        *)
(*                                                                           *)
(* Data found outside the logic (a certificate, an oracle's answer) can be   *)
(* built directly as a :cval literal. cval_literal ty v is the theorem       *)
(*   |- from (to v) = v          (from, to: the encoding of ty)              *)
(* that v encodes a value of type ty, namely to v. It comes from evaluating  *)
(* an acceptance test on v with Kernel.compute, and not from encoding a HOL  *)
(* term by rewriting. cval_trans_literal names the value, for use with       *)
(* cval_eval. cval_prepare translates a term once, to be evaluated with      *)
(* cval_eval_with for many values of its free variables.                     *)
(*                                                                           *)
(* Not in HOL4. CakeML has the technique for one type, its register          *)
(* allocator's oracle (cv_translator/reg_alloc_oracle_cvScript.sml), testing *)
(* that re-encoding to v gives v. That test does not suit pairs, for which   *)
(* to is unspecified on a number; the test here checks the literal's shape.  *)
(* ========================================================================= *)

needs "candle/cval/cval_datatype.ml";;

(* ------------------------------------------------------------------------- *)
(* Acceptance tests: a compute function k with                               *)
(* |- !v. cval_c2b (k v) ==> ?x. from x = v. The value of k is Cexp_num 1 on *)
(* the literals it accepts.                                                  *)
(* ------------------------------------------------------------------------- *)

let CVAL_C2B_IF = prove
 (`!a b c. cval_c2b (Cexp_if a b c) <=>
           cval_c2b a /\ cval_c2b b \/ ~cval_c2b a /\ cval_c2b c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CVAL_IF] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[]);;

let CVAL_C2B_COND_0 = prove
 (`!p b. cval_c2b (if p then b else Cexp_num 0) <=> p /\ cval_c2b b`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[CVAL_C2B]);;

let CVAL_C2B_0_1 = prove
 (`(cval_c2b (Cexp_num 0) <=> F) /\ (cval_c2b (Cexp_num 1) <=> T)`,
  REWRITE_TAC[ONE; CVAL_C2B; NOT_SUC]);;

let CVAL_C2B_ISPAIR = prove
 (`!v. cval_c2b (Cexp_ispair v) <=> ?p q. v = Cexp_pair p q`,
  GEN_TAC THEN STRUCT_CASES_TAC(SPEC `v:cval` CVAL_CASES) THEN
  REWRITE_TAC[cexp_ispair_def; ONE; CVAL_C2B; NOT_SUC; CVAL_INJ;
              CVAL_DISTINCT] THEN
  MESON_TAC[]);;

let CVAL_C2B_EQ = prove
 (`!v w. cval_c2b (Cexp_eq v w) <=> v = w`,
  REWRITE_TAC[CVAL_EQ; CVAL_C2B_B2C]);;

let CVAL_C2B_LESS = prove
 (`!v m. cval_c2b (Cexp_if (Cexp_ispair v) (Cexp_num 0)
                           (Cexp_less v (Cexp_num m))) <=>
         ?n. v = Cexp_num n /\ n < m`,
  GEN_TAC THEN STRUCT_CASES_TAC(SPEC `v:cval` CVAL_CASES) THEN
  REWRITE_TAC[cexp_ispair_def; CVAL_IF; CVAL_C2B; NOT_SUC; CVAL_LESS;
              CVAL_C2B_B2C; CVAL_INJ; CVAL_DISTINCT] THEN
  MESON_TAC[]);;

let CVAL_ACCEPT_LITERAL = prove
 (`!f:A->cval t k. cval_from_to f t
     ==> (!v. cval_c2b (k v) ==> ?x. f x = v)
     ==> !v. k v = Cexp_num 1 ==> f (t v) = v`,
  REWRITE_TAC[cval_from_to_def] THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:cval`) THEN
  ASM_REWRITE_TAC[ONE; CVAL_C2B; NOT_SUC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` (SUBST1_TAC o SYM)) THEN
  ASM_REWRITE_TAC[]);;

(* The tests of the types whose encoders have no constructor equations. *)

let cval_accept_unit_def = new_definition
  `cval_accept_unit v = Cexp_eq v (Cexp_num 0)`;;

let CVAL_ACCEPT_UNIT = prove
 (`!v. cval_c2b (cval_accept_unit v) ==> ?x. cval_from_unit x = v`,
  REWRITE_TAC[cval_accept_unit_def; CVAL_C2B_EQ; cval_from_unit_def] THEN
  MESON_TAC[]);;

let cval_accept_bool_def = new_definition
  `cval_accept_bool v = Cexp_if (Cexp_ispair v) (Cexp_num 0)
                                (Cexp_less v (Cexp_num 2))`;;

let CVAL_ACCEPT_BOOL = prove
 (`!v. cval_c2b (cval_accept_bool v) ==> ?x. cval_b2c x = v`,
  REWRITE_TAC[cval_accept_bool_def; CVAL_C2B_LESS;
              ARITH_RULE `n < 2 <=> n = 0 \/ n = 1`] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [EXISTS_TAC `F`; EXISTS_TAC `T`] THEN REWRITE_TAC[CVAL_REP_BOOL]);;

let cval_accept_num_def = new_definition
  `cval_accept_num v = Cexp_if (Cexp_ispair v) (Cexp_num 0) (Cexp_num 1)`;;

let CVAL_ACCEPT_NUM = prove
 (`!v. cval_c2b (cval_accept_num v) ==> ?x. Cexp_num x = v`,
  GEN_TAC THEN STRUCT_CASES_TAC(SPEC `v:cval` CVAL_CASES) THEN
  REWRITE_TAC[cval_accept_num_def; cexp_ispair_def; CVAL_IF; CVAL_C2B;
              NOT_SUC] THEN
  MESON_TAC[]);;

let cval_accept_char_def = new_definition
  `cval_accept_char v = Cexp_if (Cexp_ispair v) (Cexp_num 0)
                                (Cexp_less v (Cexp_num 256))`;;

let CVAL_FROM_TO_CHAR_NUM = prove
 (`!n. n < 256 ==> cval_from_char (cval_to_char (Cexp_num n)) = Cexp_num n`,
  REWRITE_TAC[cval_from_char_def; cval_to_char_def; cval_c2n_def; LET_DEF;
              LET_END_DEF; CVAL_INJ; cval_char_code_def] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV);;

let CVAL_ACCEPT_CHAR = prove
 (`!v. cval_c2b (cval_accept_char v) ==> ?x. cval_from_char x = v`,
  REWRITE_TAC[cval_accept_char_def; CVAL_C2B_LESS] THEN
  MESON_TAC[CVAL_FROM_TO_CHAR_NUM]);;

let cval_accept_int_def = new_definition
  `cval_accept_int v =
     Cexp_if (Cexp_ispair v)
       (Cexp_if (Cexp_ispair (Cexp_fst v)) (Cexp_num 0)
         (Cexp_if (Cexp_fst v) (Cexp_eq (Cexp_snd v) (Cexp_num 0))
           (Cexp_num 0)))
       (Cexp_num 1)`;;

let CVAL_ACCEPT_INT = prove
 (`!v. cval_c2b (cval_accept_int v) ==> ?x. cval_from_int x = v`,
  GEN_TAC THEN STRUCT_CASES_TAC(SPEC `v:cval` CVAL_CASES) THEN
  REWRITE_TAC[cval_accept_int_def; cexp_ispair_def; cexp_fst_def;
              cexp_snd_def; CVAL_IF; CVAL_C2B; NOT_SUC] THENL
   [MESON_TAC[CVAL_FROM_INT_NUM]; ALL_TAC] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[CVAL_C2B; CVAL_C2B_EQ]) THEN
  DISCH_THEN SUBST1_TAC THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  W(fun (_,w) -> STRUCT_CASES_TAC(SPEC (rand(find_term (can
      (term_match [] `Cexp_ispair v`)) w)) CVAL_CASES)) THEN
  REWRITE_TAC[cexp_ispair_def; CVAL_C2B; NOT_SUC] THEN
  MESON_TAC[CVAL_FROM_INT_NEG]);;

(* ------------------------------------------------------------------------- *)
(* The tests by type. cval_accept_add ty def th adds one, with its compute   *)
(* equation def, for a type with an encoding of the user's.                  *)
(* cval_accept_hooks: tests made on demand, e.g. for each width of word.     *)
(* ------------------------------------------------------------------------- *)

let cval_accept_db = ref ([] : (hol_type * (term * thm)) list);;

let cval_accept_add ty def th =
  let k = rator(rand(fst(dest_imp(snd(dest_forall(concl th)))))) in
  cval_code_add def;
  cval_accept_db := (ty, (k, th)) :: filter ((<>) ty o fst) !cval_accept_db;;

do_list (fun (ty, def, th) -> cval_accept_add ty def th)
  [`:1`, cval_accept_unit_def, CVAL_ACCEPT_UNIT;
   `:bool`, cval_accept_bool_def, CVAL_ACCEPT_BOOL;
   `:num`, cval_accept_num_def, CVAL_ACCEPT_NUM;
   `:char`, cval_accept_char_def, CVAL_ACCEPT_CHAR;
   `:int`, cval_accept_int_def, CVAL_ACCEPT_INT];;

let cval_accept_hooks = ref ([] : (hol_type -> (thm * thm) option) list);;

let cval_accept_known ty =
  can (assoc ty) !cval_accept_db ||
  exists (fun hook -> match hook ty with
            Some (def, th) -> cval_accept_add ty def th; true
          | None -> false) !cval_accept_hooks;;

(* ------------------------------------------------------------------------- *)
(* The test of any other type, from the equations                            *)
(* from (C x1 .. xn) = pattern of its encoder: a pattern consists of pairs,  *)
(* constants and encoded arguments (cval_accept_leaf). Types that reach each *)
(* other through their constructors' arguments (a datatype and the lists of  *)
(* it that it contains) are tested by one function, whose first argument     *)
(* selects the type.                                                         *)
(* ------------------------------------------------------------------------- *)

let cval_accept_leaf pat = is_comb pat && is_var(rand pat);;

let cval_accept_clauses ty =
  if is_vartype ty then
    failwith ("cval_literal: type variable " ^ string_of_type ty) else
  let from_tm = cval_from_for ty in
  let op = fst(dest_type ty) in
  if not (mem op ["list"; "option"; "sum"; "prod"] ||
          can (assoc op) !cval_datatypes) then
    failwith ("cval_literal: no acceptance test for " ^ string_of_type ty ^
              "; add one with cval_accept_add") else
  map (fun th ->
         let th = SPEC_ALL th in
         INSTANTIATE (term_match [] (rator(lhs(concl th))) from_tm) th)
      (CONJUNCTS(SPEC_ALL(cval_from_def_of op)));;

let rec cval_accept_leaf_types pat =
  if cval_accept_leaf pat then [type_of(rand pat)]
  else if is_cval_pair pat then
    let p, q = dest_cval_pair pat in
    union (cval_accept_leaf_types p) (cval_accept_leaf_types q)
  else [];;

(* The types without a test that ty's encoding uses, ty included, with their *)
(* encoders' equations.                                                      *)
let cval_accept_reach ty =
  let rec go found tys =
    match tys with
      [] -> found
    | ty::rest ->
        if can (assoc ty) found || cval_accept_known ty then go found rest else
        let cls = cval_accept_clauses ty in
        go ((ty, cls) :: found)
           (itlist (union o cval_accept_leaf_types o rhs o concl) cls rest) in
  go [] [ty];;

let CVAL_SELECT_EQ = prove
 (`!m a b. Cexp_if (Cexp_eq (Cexp_num m) (Cexp_num m)) a b = a`,
  REWRITE_TAC[CVAL_IF; CVAL_C2B_EQ]);;

let CVAL_SELECT_NE = prove
 (`!m n a b. (m = n <=> F)
             ==> Cexp_if (Cexp_eq (Cexp_num m) (Cexp_num n)) a b = b`,
  SIMP_TAC[CVAL_IF; CVAL_C2B_EQ; CVAL_INJ]);;

let CVAL_SIZE_FST_SND = prove
 (`(!v. cval_sum_size (Cexp_fst v) <= cval_sum_size v) /\
   (!v. cval_sum_size (Cexp_snd v) <= cval_sum_size v) /\
   (!v. cval_c2b (Cexp_ispair v)
        ==> cval_sum_size (Cexp_fst v) < cval_sum_size v /\
            cval_sum_size (Cexp_snd v) < cval_sum_size v)`,
  REPEAT CONJ_TAC THEN GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `v:cval` CVAL_CASES) THEN
  REWRITE_TAC[cexp_ispair_def; cexp_fst_def; cexp_snd_def; CVAL_C2B;
              cval_sum_size_def] THEN
  ARITH_TAC);;

(* The recursion of the test of a family of n types: on the size of the      *)
(* literal, then on the selector. The recursive calls come after the tests   *)
(* of the literal's shape and outside of them, where the conditions of       *)
(* cval_define keep these tests as hypotheses.                               *)
let cval_accept_termination_tac single n =
  let le_fst, rest = CONJ_PAIR CVAL_SIZE_FST_SND in
  let le_snd, lt_pair = CONJ_PAIR rest in
  let m = if single then `cval_sum_size` else
    subst [mk_small_numeral n, `n:num`]
      `\p:cval#cval. n * cval_sum_size (SND p) + cval_c2n (FST p)` in
  (* the hypotheses on sizes, and the facts about each Cexp_fst and Cexp_snd *)
  let size_tac (asl, w) =
    let has_size = can (find_term ((=) `cval_sum_size`)) in
    let hyps = filter (has_size o concl) (map snd asl) in
    let le tm =
      if is_cval_fst tm then SPEC (rand tm) le_fst
      else if is_cval_snd tm then SPEC (rand tm) le_snd
      else failwith "" in
    let les = mapfilter le (itlist (union o find_terms (can le))
                                   (w :: map concl hyps) []) in
    let lts = mapfilter (MATCH_MP lt_pair o snd) asl in
    MAP_EVERY MP_TAC (hyps @ les @ lts) (asl, w) in
  EXISTS_TAC(mk_icomb(`MEASURE:(A->num)->A->A->bool`, m)) THEN
  REWRITE_TAC[WF_MEASURE; FORALL_PAIR_THM; MEASURE; CVAL_C2B_COND_0;
              CVAL_C2B_EQ] THEN
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    let l, r = dest_eq(concl th) in
    if is_var l && not (vfree_in l r) then SUBST_ALL_TAC th
    else failwith "")) THEN
  size_tac THEN REWRITE_TAC[cval_c2n_def] THEN ARITH_TAC;;

let cval_accept_count = ref 0;;

(* Defines the test of the types fam (each with its encoder's equations),    *)
(* all of whose other argument types have tests.                             *)
let cval_accept_define fam =
  (* a type whose encoding is that of another type of the family (one         *)
  (* constructor with one argument) comes after it                           *)
  let same (_, cls) = filter (can (C assoc fam))
    (map (type_of o rand) (filter cval_accept_leaf (map (rhs o concl) cls))) in
  let rec order don l =
    if l = [] then don else
    let ready, later = partition
      (fun t -> forall (can (C assoc don)) (same t)) l in
    if ready = [] then failwith "cval_literal: circular encoding"
    else order (don @ ready) later in
  let fam = order [] fam in
  let tys = map fst fam in
  let single = length tys = 1 in
  incr cval_accept_count;
  let name = "cval_accept_" ^ fst(dest_type(hd tys)) ^ "_" ^
             string_of_int !cval_accept_count in
  let v = `v:cval` and s = `s:cval` in
  let kv = mk_var(name, if single then `:cval->cval`
                        else `:cval->cval->cval`) in
  let sel i = mk_cval_num(mk_small_numeral i) in
  let test_in kv ty =
    if mem ty tys then if single then kv else mk_comb(kv, sel(index ty tys))
    else fst(assoc ty !cval_accept_db) in
  let zero = `Cexp_num 0` and one = `Cexp_num 1` in
  let conj_of l = if l = [] then one else
                  end_itlist (fun a b -> mk_cval_if(a, b, zero)) l in
  (* the tests of a pattern's pairs and constants, and of its arguments *)
  let rec tests pat w =
    if cval_accept_leaf pat
    then [], [mk_comb(test_in kv (type_of(rand pat)), w)]
    else if is_cval_pair pat then
      let p, q = dest_cval_pair pat in
      let ps, pa = tests p (mk_cval_fst w)
      and qs, qa = tests q (mk_cval_snd w) in
      mk_cval_ispair w :: ps @ qs, pa @ qa
    else if is_cval_num pat && frees pat = [] then [mk_cval_eq(w, pat)], []
    else failwith ("cval_literal: encoder equation " ^ string_of_term pat) in
  let body (_, cls) =
    itlist (fun th rest ->
              let shape, args = tests (rhs(concl th)) v in
              if shape = [] then conj_of args
              else mk_cval_if(conj_of shape, conj_of args, rest))
           cls zero in
  let bodies = map body fam in
  let eq =
    if single then mk_eq(mk_comb(kv, v), hd bodies) else
    mk_eq(mk_comb(mk_comb(kv, s), v),
          itlist2 (fun i b e -> mk_cval_if(mk_cval_eq(s, sel i), b, e))
                  (0--(length tys - 1)) bodies zero) in
  let def = SPEC_ALL(
    if vfree_in kv (rhs eq) then cval_define name eq
           (Some(cval_accept_termination_tac single (length tys)))
    else new_definition eq) in
  let kc = repeat rator (lhs(concl def)) in
  (* |- test of the i-th type at v = its body *)
  let def_at i =
    if single then def else
    let rec select th =
      let c, bs = strip_comb(rhs(concl th)) in
      match bs with
        [tst; a; b] ->
          let n = rand(rand tst) in
          if n = rand(sel i) then TRANS th (SPECL [n; a; b] CVAL_SELECT_EQ)
          else
            let ne = SPECL [rand(sel i); n; a; b] CVAL_SELECT_NE in
            select (TRANS th (MP ne (NUM_EQ_CONV(lhand(lhand(concl ne))))))
      | _ -> th in
    select (INST [sel i, s] def) in
  let goal_of w ty =
    let x = mk_var("x", ty) in
    mk_imp(mk_comb(`cval_c2b`, mk_comb(test_in kc ty, w)),
           mk_exists(x, mk_eq(mk_comb(cval_from_for ty, x), w))) in
  let others = map snd (map snd !cval_accept_db) in
  (* An accepted component: the value it encodes, by its type's theorem or,  *)
  (* for a type of the family, by the induction hypothesis (by an earlier    *)
  (* conjunct if the component is the whole literal).                        *)
  let component_tac = FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if not (is_comb c && rator c = `cval_c2b` && is_comb(rand c))
    then failwith "" else
    let w = rand(rand c) in
    let use ith = CHOOSE_THEN (SUBST_ALL_TAC o SYM) (tryfind (C MP th) ith) in
    if repeat rator (rand c) = kc then
      FIRST_ASSUM(fun ih -> use [ih]) ORELSE
      FIRST_ASSUM(fun ih ->
        let i = SPEC w ih in
        let size = prove(fst(dest_imp(concl i)),
                         REWRITE_TAC[CVAL_SUM_SIZE_CLAUSES] THEN ARITH_TAC) in
        use (CONJUNCTS(MP i size)))
    else use (mapfilter (SPEC w) others)) in
  let subst_tac = FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_eq c && is_var(lhs c) && type_of(lhs c) = `:cval` then
      SUBST_ALL_TAC th THEN
      RULE_ASSUM_TAC(PURE_REWRITE_RULE[cexp_fst_def; cexp_snd_def])
    else failwith "") in
  let split_tac = FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_conj c || is_disj c || is_exists c then STRIP_ASSUME_TAC th
    else failwith "") in
  let type_tac i (_, cls) =
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [def_at i] THEN
    PURE_REWRITE_TAC[CVAL_C2B_IF; CVAL_C2B_0_1; AND_CLAUSES; OR_CLAUSES;
                     NOT_CLAUSES; CVAL_C2B_ISPAIR; CVAL_C2B_EQ] THEN
    DISCH_THEN STRIP_ASSUME_TAC THEN
    REPEAT(split_tac ORELSE subst_tac) THEN REPEAT component_tac THEN
    PURE_REWRITE_TAC(map GSYM cls) THEN MESON_TAC[] in
  let th = prove
   (mk_forall(v, list_mk_conj(map (goal_of v) tys)),
    MATCH_MP_TAC CVAL_SIZE_IND THEN X_GEN_TAC v THEN DISCH_TAC THEN
    let tacs = map2 type_tac (0--(length tys - 1)) fam in
    end_itlist (fun t1 t2 ->
      MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
      CONJ_TAC THENL [t1; DISCH_THEN ASSUME_TAC THEN t2]) tacs) in
  do_list (fun (ty, th) -> cval_accept_add ty def (GEN v th))
          (zip tys (CONJUNCTS(SPEC v th)));;

let rec cval_accept_make ty =
  if not (cval_accept_known ty) then
    let reach = cval_accept_reach ty in
    let fam, below = partition
      (fun (u, _) -> u = ty || can (assoc ty) (cval_accept_reach u)) reach in
    do_list (cval_accept_make o fst) below;
    cval_accept_define fam;;

(* ------------------------------------------------------------------------- *)
(* Literals.                                                                 *)
(* ------------------------------------------------------------------------- *)

(* compute, its equations prepared once *)
let cval_compute_with eqs =
  let eqs = map (REWRITE_RULE[LET_END_DEF]) eqs in
  fun tm -> Kernel.compute (COMPUTE_INIT_THMS, eqs) tm;;

let cval_literal_tests = ref ([] : (hol_type * (conv * thm)) list);;

let cval_literal_test ty =
  try assoc ty !cval_literal_tests with Failure _ ->
  cval_accept_make ty;
  let k, th = assoc ty !cval_accept_db in
  let th = MP (ISPEC k (MATCH_MP CVAL_ACCEPT_LITERAL (cval_from_to_for ty)))
              th in
  let r = cval_compute_with (cval_eqs_for k), th in
  cval_literal_tests := (ty, r) :: !cval_literal_tests; r;;

(* |- from (to v) = v *)
let cval_literal ty v =
  let cnv, th = cval_literal_test ty in
  let th = SPEC v th in
  let l, r = dest_eq(fst(dest_imp(concl th))) in
  let ev = cnv l in
  if rand(concl ev) = r then MP th ev else
  failwith ("cval_literal: the literal does not encode a value of type " ^
            string_of_type ty);;

(* |- name = to v, a new constant represented by the literal v (as            *)
(* cval_trans_deep_embedding does for a constant whose value is a HOL term). *)
let cval_trans_literal name ty v =
  let th = cval_literal ty v in
  let def = new_definition(mk_eq(mk_var(name, ty), rand(lhs(concl th)))) in
  cval_trans_deep_embedding (K th) def; def;;

(* ------------------------------------------------------------------------- *)
(* One translation, many evaluations. cval_prepare xs tm translates tm, with *)
(* free variables xs; cval_eval_with p ths, for ths the theorems             *)
(* |- from Xi = li (by cval_literal, say), is |- from tm' = l with tm' the   *)
(* instance of tm at the Xi and l the literal it evaluates to. tm must have  *)
(* no precondition.                                                          *)
(* ------------------------------------------------------------------------- *)

type cval_prepared =
  { cval_prep_vars : term list; cval_prep_lits : term list;
    cval_prep_thm : thm; cval_prep_conv : conv };;

let cval_prepare xs tm =
  let rth = cval_rep_for [] tm in
  if cval_rep_pre(concl rth) <> `T` then
    failwith ("cval_prepare: precondition " ^
              string_of_term (cval_rep_pre(concl rth))) else
  let rth = MP (CONV_RULE (REWR_CONV cval_rep_def) rth) TRUTH in
  let ls = map (fun x -> mk_var("l_" ^ fst(dest_var x), `:cval`)) xs in
  let eqs = map2 (fun x l ->
              mk_eq(mk_comb(cval_from_for(type_of x), x), l)) xs ls in
  let th = CONV_RULE (RAND_CONV (PURE_REWRITE_CONV (map ASSUME eqs))) rth in
  { cval_prep_vars = xs; cval_prep_lits = ls;
    cval_prep_thm = itlist DISCH eqs th;
    cval_prep_conv = cval_compute_with (cval_eqs_for (rand(concl th))) };;

let cval_eval_with p ths =
  let inst = zip (map (rand o lhs o concl) ths) p.cval_prep_vars @
             zip (map (rand o concl) ths) p.cval_prep_lits in
  CONV_RULE (RAND_CONV p.cval_prep_conv)
            (rev_itlist (fun th imp -> MP imp th) ths
                        (INST inst p.cval_prep_thm));;
