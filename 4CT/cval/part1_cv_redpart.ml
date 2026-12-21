(* ========================================================================= *)
(* 4CT/cval/part1_cv_redpart.ml                                              *)
(*                                                                           *)
(* The reducibility test redpart (redpart.ml) and the discharge bound check  *)
(* check_dbound1 (hubcap.ml) translated to cv code (candle/cval/cval.ml),    *)
(* for evaluation by Kernel.compute: a variant of redpart_eval.ml giving     *)
(* the same theorem THE_DBOUND1_CHECK.  The quiz tree is part1_cv_quiz.ml's, *)
(* represented by its value (cval_trans_deep_embedding).                     *)
(*                                                                           *)
(* Equations stand in for four groups of definitions:                        *)
(*   cmp_range      by the interval bounds rlo, rhi, rbounded (part.ml);     *)
(*   red_pcons      with its let-bound function applied in place;            *)
(*   redpart_loop   and the 18 functions it passes itself to as red_rec,     *)
(*                  as one first-order mutual system, translated with a      *)
(*                  termination proof;                                       *)
(*   converse_part  with its part->part continuations as part options        *)
(*                  (SOME pre for \q. cat_part pre q, NONE for \q. Pnil).    *)
(* check_dbound1 and check_dbound1_rec are translated at                     *)
(* redp = redpart the_quiz_tree, by named abbreviations.                     *)
(* ========================================================================= *)

needs "4CT/cval/part1_cv_quiz.ml";;

cval_trans_deep_embedding (cval_from_eval_conv ()) P1CV_THE_QUIZ_TREE_VALUE;;

(* ------------------------------------------------------------------------- *)
(* cmp_range by the bounds of the two intervals (every prange is an          *)
(* interval [rlo, rhi], unbounded above when ~rbounded).                     *)
(* ------------------------------------------------------------------------- *)

let P1CV_MEM_RANGE = prove
 (`!r n. mem_range r n <=> rlo r <= n /\ (rbounded r ==> n <= rhi r)`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `r:prange` (cases "prange")) THEN
  REWRITE_TAC[mem_range; rlo; rhi; rbounded] THEN ARITH_TAC);;

let P1CV_RANGE_NONEMPTY = prove
 (`!r. rbounded r ==> rlo r <= rhi r`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `r:prange` (cases "prange")) THEN
  REWRITE_TAC[rlo; rhi; rbounded] THEN ARITH_TAC);;

let P1CV_INTERVAL_SUBSET = prove
 (`!l1 h1 b1 l2 h2 b2.
     (b1 ==> l1 <= h1)
     ==> ((!n. l1 <= n /\ (b1 ==> n <= h1) ==> l2 <= n /\ (b2 ==> n <= h2)) <=>
          l2 <= l1 /\ (b2 ==> b1 /\ h1 <= h2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL
   [DISCH_THEN(fun th -> MAP_EVERY (fun t -> MP_TAC(SPEC t th))
                           [`l1:num`; `h1:num`; `l1 + h2 + 1`]);
    DISCH_TAC THEN GEN_TAC] THEN
  POP_ASSUM_LIST(MAP_EVERY MP_TAC) THEN
  BOOL_CASES_TAC `b1:bool` THEN BOOL_CASES_TAC `b2:bool` THEN ARITH_TAC);;

let P1CV_INTERVAL_DISJOINT = prove
 (`!l1 h1 b1 l2 h2 b2.
     (b1 ==> l1 <= h1) /\ (b2 ==> l2 <= h2)
     ==> ((!n. l1 <= n /\ (b1 ==> n <= h1) ==> ~(l2 <= n /\ (b2 ==> n <= h2))) <=>
          (b1 /\ h1 < l2) \/ (b2 /\ h2 < l1))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL
   [DISCH_THEN(fun th -> MAP_EVERY (fun t -> MP_TAC(SPEC t th))
                           [`l1:num`; `l2:num`]);
    DISCH_TAC THEN GEN_TAC] THEN
  POP_ASSUM_LIST(MAP_EVERY MP_TAC) THEN
  BOOL_CASES_TAC `b1:bool` THEN BOOL_CASES_TAC `b2:bool` THEN ARITH_TAC);;

let P1CV_CMP_RANGE = prove
 (`!r1 r2. cmp_range r1 r2 =
     if rlo r2 <= rlo r1 /\ (rbounded r2 ==> rbounded r1 /\ rhi r1 <= rhi r2)
     then Psubset
     else if (rbounded r1 /\ rhi r1 < rlo r2) \/ (rbounded r2 /\ rhi r2 < rlo r1)
     then Pdisjoint else Pstraddle`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cmp_range; P1CV_MEM_RANGE] THEN
  SIMP_TAC[P1CV_INTERVAL_SUBSET; P1CV_INTERVAL_DISJOINT; P1CV_RANGE_NONEMPTY]);;

(* ------------------------------------------------------------------------- *)
(* red_pcons with its let-bound function rpc applied in place: a let binds   *)
(* a value, and a cv value is not a function.                                *)
(* ------------------------------------------------------------------------- *)

let P1CV_RED_PCONS =
  GEN_ALL(CONV_RULE (RAND_CONV (REWRITE_CONV[LET_DEF; LET_END_DEF] THENC
                                TOP_DEPTH_CONV BETA_CONV))
                    (SPEC_ALL red_pcons));;

cval_auto_defs := P1CV_CMP_RANGE :: P1CV_RED_PCONS :: !cval_auto_defs;;

(* ------------------------------------------------------------------------- *)
(* redpart_loop qt ahub (SUC d) passes redpart_loop qt ahub d as red_rec to  *)
(* red_zpart, which hands it down to red_pcons.  Each of the 18 functions    *)
(* f red_rec x... gets p1cv_f lqt lah ld x... = f (redpart_loop lqt lah ld)  *)
(* x..., and its equations follow from f's with red_rec instantiated and the *)
(* calls folded: with redpart_loop's equation, a first-order mutual system.  *)
(* ------------------------------------------------------------------------- *)

let p1cv_red_defs =
  [red_zpart; red_zpart_rec; red_zpart_step; red_zpart_cases; red_qzt_leaf;
   red_popqzp; red_pop; red_pop_loc; red_popr_spoke; red_popr_hat;
   red_popl_spoke; red_popl_hat; red_popl_fan1l; red_popl_fan2l;
   red_popl_fan3l; red_popl_fan1r; red_popl_fan2r; red_popl_fan3r];;

let p1cv_loop_args = [`lqt:quiz_tree`; `lah:qarity`; `ld:num`];;
let p1cv_loop_rec = `redpart_loop lqt lah ld`;;

let p1cv_red_abbrev th =
  let f = repeat rator (lhs(snd(strip_forall(hd(conjuncts(concl th)))))) in
  let tys = tl(fst(splitlist dest_fun_ty (type_of f))) in
  let xs = map2 (fun i ty -> mk_var("x" ^ string_of_int i, ty))
                (1--length tys) tys in
  let ty = itlist (mk_fun_ty o type_of) (p1cv_loop_args @ xs) bool_ty in
  new_definition(mk_eq(list_mk_comb(mk_var("p1cv_" ^ fst(dest_const f), ty),
                                    p1cv_loop_args @ xs),
                       list_mk_comb(f, p1cv_loop_rec :: xs)));;

let p1cv_red_abbrevs = map p1cv_red_abbrev p1cv_red_defs;;

let p1cv_fold = PURE_REWRITE_RULE (map GSYM p1cv_red_abbrevs);;

let p1cv_red_fo th =
  let inst c = INST [p1cv_loop_rec, `red_rec:part->bool`] c in
  end_itlist CONJ
    (map (fun c -> GEN_ALL(p1cv_fold
                    (CONV_RULE (DEPTH_CONV BETA_CONV)
                      (PURE_REWRITE_RULE[P1CV_RED_PCONS] (inst c)))))
         (map SPEC_ALL (CONJUNCTS th)));;

let P1CV_REDPART_LOOP = p1cv_fold redpart_loop;;

let P1CV_REDPART_SYSTEM =
  end_itlist CONJ (P1CV_REDPART_LOOP :: map p1cv_red_fo p1cv_red_defs);;

(* ------------------------------------------------------------------------- *)
(* Termination of the merged cv function (selector first, then the          *)
(* arguments as a tuple of cvals): lexicographic on the size of the fuel,    *)
(* then a rank following the call graph (redpart_loop 0, the red_pop*        *)
(* functions 1, up to red_zpart 9), then the decreasing argument of the      *)
(* three self-recursive functions (red_zpart_rec's fuel, red_qzt_leaf's      *)
(* tree, red_popqzp's question).                                             *)
(* ------------------------------------------------------------------------- *)

let p1cv_lex3 = new_definition
 `p1cv_lex3 (u:num#num#num) v <=>
    FST u < FST v \/
    FST u = FST v /\
    (FST(SND u) < FST(SND v) \/
     FST(SND u) = FST(SND v) /\ SND(SND u) < SND(SND v))`;;

let P1CV_WF_LEX3 = prove
 (`!f:A->num#num#num.
     WF (\a b. FST(f a) < FST(f b) \/
               FST(f a) = FST(f b) /\
               (FST(SND(f a)) < FST(SND(f b)) \/
                FST(SND(f a)) = FST(SND(f b)) /\
                SND(SND(f a)) < SND(SND(f b))))`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`(<):num->num->bool`;
                 `\(r1,s1) (r2,s2). (r1:num) < r2 \/ r1 = r2 /\ (s1:num) < s2`]
                WF_LEX) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[WF_num] THEN MATCH_MP_TAC WF_LEX THEN REWRITE_TAC[WF_num];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o ISPEC `f:A->num#num#num` o MATCH_MP WF_MEASURE_GEN) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
  SPEC_TAC(`f (x':A):num#num#num`, `v:num#num#num`) THEN
  SPEC_TAC(`f (x:A):num#num#num`, `u:num#num#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[FST; SND]);;

let P1CV_WF_LEX3_MEASURE = prove
 (`!f:A->num#num#num. WF (\a b. p1cv_lex3 (f a) (f b))`,
  REWRITE_TAC[p1cv_lex3; P1CV_WF_LEX3]);;

(* A tail call's obligation !y. R y new ==> R y old follows from new <= old. *)
let P1CV_LEX3_TAIL = prove
 (`!f:A->num#num#num u v.
     (u = v \/ p1cv_lex3 u v) ==> !y. p1cv_lex3 (f y) u ==> p1cv_lex3 (f y) v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[p1cv_lex3] THEN ARITH_TAC);;

(* selectors: 0 redpart_loop, then p1cv_red_defs in order; ranks and the    *)
(* (selector, tuple component) of each self-recursive function's argument   *)
let p1cv_red_ranks = [0; 9; 8; 7; 6; 5; 4; 3; 2] @ replicate 1 10;;
let p1cv_red_own = [2, 9; 5, 11; 6, 7];;

let p1cv_red_meas =
  let arity th = length(snd(strip_comb(lhs(snd(strip_forall
                   (hd(conjuncts(concl th)))))))) in
  let n = itlist (max o arity) (CONJUNCTS P1CV_REDPART_SYSTEM) 0 + 1 in
  let t = mk_var("t", end_itlist (fun a b -> mk_type("prod",[a;b]))
                                 (replicate `:cval` n)) in
  let rec access i k tm =
    if k = 1 then tm
    else if i = 0 then mk_icomb(mk_const("FST",[]), tm)
    else access (i - 1) (k - 1) (mk_icomb(mk_const("SND",[]), tm)) in
  let sel = access 0 n t in
  let size i = mk_comb(`cval_sum_size`, access i n t) in
  let is_sel i = mk_eq(sel, mk_comb(`Cexp_num`, mk_small_numeral i)) in
  let rec ranks i l = match l with
      [r] -> mk_small_numeral r
    | r::rest -> mk_cond(is_sel i, mk_small_numeral r, ranks (i + 1) rest)
    | [] -> `0` in
  let own = itlist (fun (i, k) e -> mk_cond(is_sel i, size k, e))
                   p1cv_red_own `0` in
  let b = mk_pair(size 3, mk_pair(ranks 0 p1cv_red_ranks, own)) in
  new_definition(mk_eq(mk_comb(mk_var("p1cv_red_meas",
                                      mk_fun_ty (type_of t) (type_of b)), t), b));;

let p1cv_red_rel =
  let t = rand(lhs(snd(dest_forall(concl p1cv_red_meas)))) in
  let f = mk_const("p1cv_red_meas", []) in
  let a = mk_var("a", type_of t) and b = mk_var("b", type_of t) in
  list_mk_abs([a; b], list_mk_comb(`p1cv_lex3`, [mk_comb(f, a); mk_comb(f, b)]));;

let p1cv_obligation_tac =
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  (fun (asl, w as g) ->
     if is_forall w then MATCH_MP_TAC P1CV_LEX3_TAIL g else ALL_TAC g) THEN
  REWRITE_TAC[p1cv_lex3; p1cv_red_meas; FST; SND; PAIR_EQ] THEN
  CVAL_TERMINATION_TAC;;

let p1cv_red_term_tac =
  EXISTS_TAC p1cv_red_rel THEN CONJ_TAC THENL
   [MATCH_ACCEPT_TAC P1CV_WF_LEX3_MEASURE;
    REPEAT CONJ_TAC THEN p1cv_obligation_tac];;

let p1cv_red_pre =
  match cval_trans_loop (Some "") (Some p1cv_red_term_tac)
                        [Cval_def P1CV_REDPART_SYSTEM] with
    Cval_partial(_, pre) -> pre
  | Cval_total _ -> failwith "p1cv_red_pre: no precondition";;

(* ------------------------------------------------------------------------- *)
(* The preconditions (HD/TL and the like after their tests) hold: for a      *)
(* fixed fuel ld, each function's from those of the functions it calls       *)
(* (rank order, by induction for the self-recursive ones) and redpart_loop's *)
(* at ld; then redpart_loop's by induction on the fuel.                      *)
(* ------------------------------------------------------------------------- *)

let p1cv_pre_of s =
  find (fun th -> fst(dest_const(repeat rator (lhs(snd(strip_forall(concl th))))))
                  = "cval_pre_" ^ s)
       (CONJUNCTS p1cv_red_pre);;

(* !rest. pre lqt lah ld rest, the induction variable (index k) first *)
let p1cv_pre_stmt s k =
  let pc, args = strip_comb(lhs(snd(strip_forall(concl(p1cv_pre_of s))))) in
  let rest = map2 (fun i a -> mk_var("y" ^ string_of_int i, type_of a))
                  (0--(length args - 4)) (tl(tl(tl args))) in
  let qs = if k < 0 then rest else el k rest :: filter ((<>) (el k rest)) rest in
  list_mk_forall(qs, list_mk_comb(pc, p1cv_loop_args @ rest));;

let p1cv_pre_case_tac s facts lemmas =
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[p1cv_pre_of s] THEN
  REWRITE_TAC facts THEN REPEAT STRIP_TAC THEN cval_unwind_tac THEN
  ASM_REWRITE_TAC lemmas;;

let p1cv_pre_prove (s, k, ind, facts) lemmas =
  let tac = if k < 0 then p1cv_pre_case_tac s facts lemmas
            else MATCH_MP_TAC ind THEN REPEAT CONJ_TAC THEN
                 p1cv_pre_case_tac s facts lemmas in
  cval_prove_hyp(p1cv_pre_stmt s k, tac);;

let p1cv_pre_order =
  map (fun s -> s, -1, TRUTH, [])
    ["p1cv_red_popr_spoke"; "p1cv_red_popr_hat"; "p1cv_red_popl_spoke";
     "p1cv_red_popl_hat"; "p1cv_red_popl_fan1l"; "p1cv_red_popl_fan2l";
     "p1cv_red_popl_fan3l"; "p1cv_red_popl_fan1r"; "p1cv_red_popl_fan2r";
     "p1cv_red_popl_fan3r"; "p1cv_red_pop_loc"; "p1cv_red_pop"] @
  ["p1cv_red_popqzp", 3, question_INDUCT,
     [injectivity "question"; distinctness "question"];
   "p1cv_red_qzt_leaf", 7, quiz_tree_INDUCT,
     [injectivity "quiz_tree"; distinctness "quiz_tree"];
   "p1cv_red_zpart_cases", -1, TRUTH, [];
   "p1cv_red_zpart_step", -1, TRUTH, [];
   "p1cv_red_zpart_rec", 5, num_INDUCTION, [NOT_SUC; SUC_INJ];
   "p1cv_red_zpart", -1, TRUTH, []];;

(* each under the hypothesis !p. cval_pre_redpart_loop lqt lah ld p *)
let p1cv_pre_inner =
  rev_itlist (fun item lemmas -> p1cv_pre_prove item lemmas :: lemmas)
             p1cv_pre_order [ASSUME `!p. cval_pre_redpart_loop lqt lah ld p`];;

let P1CV_PRE_REDPART_LOOP = prove
 (`!ld lqt lah p. cval_pre_redpart_loop lqt lah ld p`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[p1cv_pre_of "redpart_loop"] THEN
  REWRITE_TAC[NOT_SUC; SUC_INJ] THEN REPEAT STRIP_TAC THEN cval_unwind_tac THEN
  MATCH_MP_TAC(GEN_ALL(DISCH_ALL(SPEC_ALL(hd p1cv_pre_inner)))) THEN
  ASM_REWRITE_TAC[]);;

cval_pre_add (EQT_INTRO (SPEC_ALL P1CV_PRE_REDPART_LOOP));;

(* ------------------------------------------------------------------------- *)
(* converse_part (part_mirror.ml) builds its result through continuations    *)
(* of type part->part, each \q. <constructors ending in q> or \q. Pnil: as   *)
(* data, SOME pre for \q. cat_part pre q and NONE for \q. Pnil, applied by   *)
(* p1cv_papp.  Each first-order function is proved equal to its original.   *)
(* ------------------------------------------------------------------------- *)

let p1cv_papp = new_recursive_definition option_RECURSION
 `(p1cv_papp NONE (q:part) = Pnil) /\
  (p1cv_papp (SOME pre) q = cat_part pre q)`;;

let p1cv_cp12_auxA = new_recursive_definition part_RECURSION
 `(p1cv_cp12_auxA s2 s1 Pnil = (Pr59, NONE:(part)option)) /\
  (p1cv_cp12_auxA s2 s1 (Pcons h23 f2 p) =
     (if f2 = Pr59 then (h23, SOME(pcons_s s1 (pcons_s s2 Pnil)))
      else if s2 = Pr55 then (h23, SOME(pcons_s s1 (Pcons Pr55 f2 Pnil)))
      else if s2 = Pr66 then (h23, SOME(pcons_s s1 (Pcons6 Pr59 f2 Pnil)))
      else if s2 = Pr77 then (h23, SOME(pcons_s s1 (Pcons7 Pr59 Pr59 f2 Pnil)))
      else (Pr59, NONE))) /\
  (p1cv_cp12_auxA s2 s1 (Pcons6 h f1 p) = (Pr59, NONE)) /\
  (p1cv_cp12_auxA s2 s1 (Pcons7 h f1 f2 p) = (Pr59, NONE)) /\
  (p1cv_cp12_auxA s2 s1 (Pcons8 h f1 f2 f3 p) = (Pr59, NONE))`;;

let p1cv_cp12_auxB = new_recursive_definition part_RECURSION
 `(p1cv_cp12_auxB s1 h12 Pnil = (Pr59, NONE:(part)option)) /\
  (p1cv_cp12_auxB s1 h12 (Pcons h23 f21 p) =
     (h23, SOME(pcons_s s1 (Pcons6 h12 f21 Pnil)))) /\
  (p1cv_cp12_auxB s1 h12 (Pcons6 h f1 p) = (Pr59, NONE)) /\
  (p1cv_cp12_auxB s1 h12 (Pcons7 h f1 f2 p) = (Pr59, NONE)) /\
  (p1cv_cp12_auxB s1 h12 (Pcons8 h f1 f2 f3 p) = (Pr59, NONE))`;;

let p1cv_cp12_auxC = new_recursive_definition part_RECURSION
 `(p1cv_cp12_auxC s1 h12 f21 Pnil = (Pr59, NONE:(part)option)) /\
  (p1cv_cp12_auxC s1 h12 f21 (Pcons h23 f22 p) =
     (h23, SOME(pcons_s s1 (Pcons7 h12 f21 f22 Pnil)))) /\
  (p1cv_cp12_auxC s1 h12 f21 (Pcons6 h f1 p) = (Pr59, NONE)) /\
  (p1cv_cp12_auxC s1 h12 f21 (Pcons7 h f1 f2 p) = (Pr59, NONE)) /\
  (p1cv_cp12_auxC s1 h12 f21 (Pcons8 h f1 f2 f3 p) = (Pr59, NONE))`;;

let p1cv_conv_part12 = new_recursive_definition part_RECURSION
 `(p1cv_conv_part12 Pnil = (Pr59, NONE:(part)option)) /\
  (p1cv_conv_part12 (Pcons s2 s1 p) = p1cv_cp12_auxA s2 s1 p) /\
  (p1cv_conv_part12 (Pcons6 s1 h12 p) = p1cv_cp12_auxB s1 h12 p) /\
  (p1cv_conv_part12 (Pcons7 s1 h12 f21 p) = p1cv_cp12_auxC s1 h12 f21 p) /\
  (p1cv_conv_part12 (Pcons8 h f1 f2 f3 p) = (Pr59, NONE))`;;

let p1cv_cp3_3 = new_recursive_definition part_RECURSION
 `(p1cv_cp3_3 h23 f31 f32 f33 Pnil = SOME(Pcons8 h23 f31 f32 f33 Pnil)) /\
  (p1cv_cp3_3 h23 f31 f32 f33 (Pcons s h p) = NONE) /\
  (p1cv_cp3_3 h23 f31 f32 f33 (Pcons6 h f1 p) = NONE) /\
  (p1cv_cp3_3 h23 f31 f32 f33 (Pcons7 h f1 f2 p) = NONE) /\
  (p1cv_cp3_3 h23 f31 f32 f33 (Pcons8 h f1 f2 f3 p) = NONE)`;;

let p1cv_cp3_2 = new_recursive_definition part_RECURSION
 `(p1cv_cp3_2 h23 f31 f32 Pnil =
     SOME(if f31 = Pr59 /\ f32 = Pr59 then Pcons Pr77 h23 Pnil
          else Pcons7 h23 f31 f32 Pnil)) /\
  (p1cv_cp3_2 h23 f31 f32 (Pcons f33 h p) = p1cv_cp3_3 h23 f31 f32 f33 p) /\
  (p1cv_cp3_2 h23 f31 f32 (Pcons6 h f1 p) = NONE) /\
  (p1cv_cp3_2 h23 f31 f32 (Pcons7 h f1 f2 p) = NONE) /\
  (p1cv_cp3_2 h23 f31 f32 (Pcons8 h f1 f2 f3 p) = NONE)`;;

let p1cv_cp3_1 = new_recursive_definition part_RECURSION
 `(p1cv_cp3_1 h23 f31 Pnil = SOME(Pcons Pr66 h23 Pnil)) /\
  (p1cv_cp3_1 h23 f31 (Pcons f32 h p) = p1cv_cp3_2 h23 f31 f32 p) /\
  (p1cv_cp3_1 h23 f31 (Pcons6 h f1 p) = NONE) /\
  (p1cv_cp3_1 h23 f31 (Pcons7 h f1 f2 p) = NONE) /\
  (p1cv_cp3_1 h23 f31 (Pcons8 h f1 f2 f3 p) = NONE)`;;

let p1cv_conv_part3 = new_recursive_definition part_RECURSION
 `(p1cv_conv_part3 h23 Pnil = SOME(Pcons Pr55 h23 Pnil)) /\
  (p1cv_conv_part3 h23 (Pcons f31 h p) = p1cv_cp3_1 h23 f31 p) /\
  (p1cv_conv_part3 h23 (Pcons6 h f1 p) = NONE) /\
  (p1cv_conv_part3 h23 (Pcons7 h f1 f2 p) = NONE) /\
  (p1cv_conv_part3 h23 (Pcons8 h f1 f2 f3 p) = NONE)`;;

let p1cv_cp4_aux = new_recursive_definition part_RECURSION
 `(p1cv_cp4_aux h34 Pnil = (Pr59, NONE:(part)option)) /\
  (p1cv_cp4_aux h34 (Pcons s4 f41 p) =
     (if f41 = Pr59 then (Pr59, SOME(Pcons s4 h34 Pnil))
      else if s4 = Pr55 then (f41, SOME(Pcons Pr55 h34 Pnil))
      else if s4 = Pr66 then (Pr59, SOME(Pcons6 h34 f41 Pnil))
      else if s4 = Pr77 then (Pr59, SOME(Pcons7 h34 f41 Pr59 Pnil))
      else (Pr59, NONE))) /\
  (p1cv_cp4_aux h34 (Pcons6 f41 h45 p) = (h45, SOME(Pcons6 h34 f41 Pnil))) /\
  (p1cv_cp4_aux h34 (Pcons7 f41 f42 h45 p) =
     (h45, SOME(Pcons7 h34 f41 f42 Pnil))) /\
  (p1cv_cp4_aux h34 (Pcons8 h f1 f2 f3 p) = (Pr59, NONE))`;;

let p1cv_conv_part4 = new_recursive_definition part_RECURSION
 `(p1cv_conv_part4 Pnil = (Pr59, NONE:(part)option)) /\
  (p1cv_conv_part4 (Pcons h34 h p) = p1cv_cp4_aux h34 p) /\
  (p1cv_conv_part4 (Pcons6 h f1 p) = (Pr59, NONE)) /\
  (p1cv_conv_part4 (Pcons7 h f1 f2 p) = (Pr59, NONE)) /\
  (p1cv_conv_part4 (Pcons8 h f1 f2 f3 p) = (Pr59, NONE))`;;

(* f = its first-order version, by cases on the last (part) argument *)
let p1cv_defun_tac defs lemmas =
  REPEAT GEN_TAC THEN
  (fun (asl, w as g) ->
     let p = last(snd(strip_comb(lhs w))) in
     STRUCT_CASES_TAC(ISPEC p (cases "part")) g) THEN
  REWRITE_TAC(defs @ lemmas) THEN REPEAT COND_CASES_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
  (FIRST_ASSUM CONTR_TAC ORELSE
   (ASM_REWRITE_TAC[FST; SND; PAIR_EQ; FUN_EQ_THM; p1cv_papp; cat_part;
                    pcons_s] THEN
    REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
    (FIRST_ASSUM CONTR_TAC ORELSE
     ASM_REWRITE_TAC[p1cv_papp; cat_part; pcons_s])));;

(* !x. f x = FST (g x), p1cv_papp (SND (g x))  and  !x. f x = p1cv_papp (g x) *)
let p1cv_defun_args g =
  let tys = fst(splitlist dest_fun_ty (type_of g)) in
  map2 (fun i t -> mk_var("a" ^ string_of_int i, t)) (1--length tys) tys;;

let p1cv_pair_stmt f g =
  let xs = p1cv_defun_args g in
  let gx = list_mk_comb(g, xs) in
  list_mk_forall(xs, mk_eq(list_mk_comb(f, xs),
    mk_pair(mk_icomb(mk_const("FST",[]), gx),
            mk_comb(`p1cv_papp`, mk_icomb(mk_const("SND",[]), gx)))));;

let p1cv_fun_stmt f g =
  let xs = p1cv_defun_args g in
  list_mk_forall(xs, mk_eq(list_mk_comb(f, xs),
                           mk_comb(`p1cv_papp`, list_mk_comb(g, xs))));;

let P1CV_CP12_AUXA = prove(p1cv_pair_stmt `cp12_auxA` `p1cv_cp12_auxA`,
  p1cv_defun_tac [cp12_auxA; p1cv_cp12_auxA] []);;
let P1CV_CP12_AUXB = prove(p1cv_pair_stmt `cp12_auxB` `p1cv_cp12_auxB`,
  p1cv_defun_tac [cp12_auxB; p1cv_cp12_auxB] []);;
let P1CV_CP12_AUXC = prove(p1cv_pair_stmt `cp12_auxC` `p1cv_cp12_auxC`,
  p1cv_defun_tac [cp12_auxC; p1cv_cp12_auxC] []);;
let P1CV_CONV_PART12 = prove(p1cv_pair_stmt `conv_part12` `p1cv_conv_part12`,
  p1cv_defun_tac [conv_part12; p1cv_conv_part12]
                 [P1CV_CP12_AUXA; P1CV_CP12_AUXB; P1CV_CP12_AUXC]);;
let P1CV_CP3_3 = prove(p1cv_fun_stmt `cp3_3` `p1cv_cp3_3`,
  p1cv_defun_tac [cp3_3; p1cv_cp3_3] []);;
let P1CV_CP3_2 = prove(p1cv_fun_stmt `cp3_2` `p1cv_cp3_2`,
  p1cv_defun_tac [cp3_2; p1cv_cp3_2] [P1CV_CP3_3]);;
let P1CV_CP3_1 = prove(p1cv_fun_stmt `cp3_1` `p1cv_cp3_1`,
  p1cv_defun_tac [cp3_1; p1cv_cp3_1] [P1CV_CP3_2]);;
let P1CV_CONV_PART3 = prove(p1cv_fun_stmt `conv_part3` `p1cv_conv_part3`,
  p1cv_defun_tac [conv_part3; p1cv_conv_part3] [P1CV_CP3_1]);;
let P1CV_CP4_AUX = prove(p1cv_pair_stmt `cp4_aux` `p1cv_cp4_aux`,
  p1cv_defun_tac [cp4_aux; p1cv_cp4_aux] []);;
let P1CV_CONV_PART4 = prove(p1cv_pair_stmt `conv_part4` `p1cv_conv_part4`,
  p1cv_defun_tac [conv_part4; p1cv_conv_part4] [P1CV_CP4_AUX]);;

let P1CV_CONVERSE_PART = prove
 (`!p1. converse_part p1 =
        let h45q4 = p1cv_conv_part4 p1 in
        let uq5 = conv_part5 (FST h45q4) (drop_part 2 p1) in
        let h23q12 = p1cv_conv_part12 (drop_part 3 p1) in
        let q3 = p1cv_conv_part3 (FST h23q12) (drop_part 5 p1) in
        (FST uq5, p1cv_papp (SND h23q12)
                    (p1cv_papp q3 (p1cv_papp (SND h45q4) (SND uq5))))`,
  GEN_TAC THEN REWRITE_TAC[converse_part; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[P1CV_CONV_PART4; P1CV_CONV_PART12; P1CV_CONV_PART3; FST; SND]);;

cval_auto_defs := P1CV_CONVERSE_PART :: !cval_auto_defs;;

let p1cv_the_drule_fork_tr = p2cv_trans the_drule_fork;;
let p1cv_pcons__tr = p2cv_trans pcons_;;

(* ------------------------------------------------------------------------- *)
(* Functions of redp (the reducibility test) at redp = redpart the_quiz_tree: *)
(* p1cv_f x... = f ... (redpart the_quiz_tree) ..., its equations from f's.  *)
(* ------------------------------------------------------------------------- *)

let p1cv_redp = `redpart the_quiz_tree`;;

let p1cv_redp_pos f =
  index `:part->bool` (fst(splitlist dest_fun_ty (type_of f)));;

let p1cv_redp_abbrev th =
  let f = repeat rator (lhs(snd(strip_forall(hd(conjuncts(concl th)))))) in
  let i = p1cv_redp_pos f in
  let atys, rty = splitlist dest_fun_ty (type_of f) in
  let xs = map2 (fun k ty -> mk_var("x" ^ string_of_int k, ty))
                (1--length atys) atys in
  let ys = filter (fun x -> x <> el i xs) xs in
  let ty = itlist (mk_fun_ty o type_of) ys rty in
  new_definition(mk_eq(list_mk_comb(mk_var("p1cv_" ^ fst(dest_const f), ty), ys),
                       list_mk_comb(f, map (fun x -> if x = el i xs then p1cv_redp
                                                    else x) xs)));;

let p1cv_redp_fo abbrevs th =
  let f, args = strip_comb(lhs(snd(strip_forall(hd(conjuncts(concl th)))))) in
  let redp = el (p1cv_redp_pos f) args in
  end_itlist CONJ
    (map (fun c -> GEN_ALL(PURE_REWRITE_RULE (map GSYM abbrevs)
                    (INST [p1cv_redp, redp] (SPEC_ALL c))))
         (CONJUNCTS th));;

(* check_dbound1_rec's HD and TL come after its test rs = [] *)
let p1cv_dbound1_abbrevs = map p1cv_redp_abbrev [check_dbound1_rec; check_dbound1];;
let P1CV_CHECK_DBOUND1_REC = p1cv_redp_fo p1cv_dbound1_abbrevs check_dbound1_rec;;
let P1CV_CHECK_DBOUND1 = p1cv_redp_fo p1cv_dbound1_abbrevs check_dbound1;;

let p1cv_check_dbound1_rec_pre = p2cv_trans P1CV_CHECK_DBOUND1_REC;;

let P1CV_PRE_CHECK_DBOUND1_REC = prove
 (`!m p rs ns. cval_pre_p1cv_check_dbound1_rec p rs ns m`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[p1cv_check_dbound1_rec_pre] THEN
  REWRITE_TAC[NOT_SUC; SUC_INJ] THEN REPEAT STRIP_TAC THEN cval_unwind_tac THEN
  RULE_ASSUM_TAC(REWRITE_RULE[]) THEN ASM_REWRITE_TAC[]);;

cval_pre_add (EQT_INTRO (SPEC_ALL P1CV_PRE_CHECK_DBOUND1_REC));;

let p1cv_check_dbound1_tr = p2cv_trans P1CV_CHECK_DBOUND1;;

(* ------------------------------------------------------------------------- *)
(* THE_DBOUND1_CHECK (redpart_eval.ml), each instance by one cv evaluation.  *)
(* ------------------------------------------------------------------------- *)

let p1cv_eval_true_conv tm =
  let th = cval_eval tm in
  if is_imp(concl th) then failwith "p1cv_eval_true_conv: precondition" else th;;

let P1CV_THE_DBOUND1_CHECK = prove
 (`!n. 5 <= n /\ n <= 8
       ==> check_dbound1 (redpart the_quiz_tree) (the_drule_fork n)
       (pcons_ n) 5`,
  REWRITE_TAC[ARITH_RULE
    `5 <= n /\ n <= 8 <=> n = 5 \/ n = 6 \/ n = 7 \/ n = 8`] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  REWRITE_TAC[GSYM(el 1 p1cv_dbound1_abbrevs)] THEN
  CONV_TAC p1cv_eval_true_conv);;
