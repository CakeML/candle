(* ========================================================================= *)
(* 4CT/cval/part2_cv.ml                                                      *)
(*                                                                           *)
(* Part 2's check_reducible translated to cv code (candle/cval/cval.ml), for *)
(* evaluation by Kernel.compute: a variant of the eval_compile path of       *)
(* part2_eval.ml, whose proved equations it uses where a definition does not *)
(* translate as it stands.                                                   *)
(* ========================================================================= *)

needs "candle/cval/cval.ml";;
needs "4CT/part2_eval.ml";;

(* ------------------------------------------------------------------------- *)
(* The ring size. cprsize is the length of a hypermap's ring; for a cubic    *)
(* program it follows the program's steps (cfmap.ml's CPRSIZE_NIL and the    *)
(* CPRSIZE_CONS lemmas), which p2cv_rsize computes. cprsize is translated as *)
(* p2cv_rsize under the precondition cubic_prog.                             *)
(* ------------------------------------------------------------------------- *)

let p2cv_rsize = define
 `p2cv_rsize [] = 2 /\
  p2cv_rsize (CONS s t) =
    p2cv_rsize t + (if s = CpY then 1 else if s = CpU then 2 else 0)`;;

let P2CV_CPRSIZE = prove
 (`!cp. cubic_prog cp ==> cprsize cp = p2cv_rsize cp`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[CUBIC_PROG_CLAUSES; CPRSIZE_NIL; p2cv_rsize] THEN
  STRUCT_CASES_TAC(SPEC `h:cpstep` (cases "cpstep")) THEN
  REWRITE_TAC[CUBIC_STEP_CLAUSES; distinctness "cpstep"; ADD_CLAUSES] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CPRSIZE_CONS_Y; CPRSIZE_CONS_U; CPRSIZE_CONS_R; CPRSIZE_CONS_H;
               CPMAP_PROPER]);;

let p2cv_rsize_tr = cval_trans p2cv_rsize;;

let P2CV_REP_CPRSIZE =
  let c = concl p2cv_rsize_tr in
  let x = rand(rand(lhs c)) in
  let c' = subst [`cprsize`, `p2cv_rsize`] c in
  prove(mk_forall(x, mk_imp(mk_comb(`cubic_prog`, x), c')),
        GEN_TAC THEN DISCH_TAC THEN
        ASM_SIMP_TAC[P2CV_CPRSIZE; GEN_ALL p2cv_rsize_tr]);;

cval_rep_add "P2CV_REP_CPRSIZE" P2CV_REP_CPRSIZE;;

let p2cv_cubic_prog_tr = cval_auto_trans cubic_prog;;

(* ------------------------------------------------------------------------- *)
(* The Kempe closure without function values: kempe_tree_closure_fn h d is   *)
(* a function and its step takes kempe_tree_closure_fn h d as an argument;   *)
(* here kempe_tree_closure at d + 1 is three calls at d, the restriction of  *)
(* each step computed once.                                                  *)
(* ------------------------------------------------------------------------- *)

let P2CV_KTC = prove
 (`(!h ctu ctr gtu.
      kempe_tree_closure h 0 ctu ctr gtu =
      (ctu, gtree_restrict gtu (GtrCons Bstack0 ctr GtrNil))) /\
   (!h d ctu ctr gtu.
      kempe_tree_closure h (SUC d) ctu ctr gtu =
      let kr1 = kempe_tree_closure h d ctu ctr gtu in
      let kr2 =
        (let ctu1 = FST kr1 in
         let gtr1 = gtree_pair_sub (SND kr1) F in
         let gtu1 = gtree_pair_sub (SND kr1) T in
         if ctree_empty ctu1 then (ctu1, GtreePair gtr1 gtu1)
         else if gtree_empty gtr1 then (ctu1, GtreePair gtr1 gtu1)
         else if gtree_empty gtu1 then (CtreeEmpty, empty_gtree_pair)
         else let p = ctree_restrict h ctu1 (CtrCons Bstack0 gtr1 CtrNil) in
              kempe_tree_closure h d (ctree_pair_sub p F)
                (ctree_rotlr (ctree_pair_sub p T)) gtu1) in
      let ctu2 = FST kr2 in
      let gtr2 = gtree_pair_sub (SND kr2) F in
      let gtu2 = gtree_pair_sub (SND kr2) T in
      if ctree_empty ctu2 then (ctu2, GtreePair gtr2 gtu2)
      else if gtree_empty gtr2 then (ctu2, GtreePair gtr2 gtu2)
      else if gtree_empty gtu2 then (CtreeEmpty, empty_gtree_pair)
      else let q = ctree_restrict h ctu2 (CtrCons Bstack0 gtr2 CtrNil) in
           kempe_tree_closure h d (ctree_pair_sub q F)
             (ctree_rotlr (ctree_pair_sub q T)) gtu2)`,
  REWRITE_TAC[kempe_tree_closure; kempe_tree_closure_fn; ktc_stepp; ktc_step;
              LET_DEF; LET_END_DEF]);;

(* ------------------------------------------------------------------------- *)
(* The restrictions as single recursions: part2_eval.ml's first-order forms  *)
(* recurse through helper constants (gtree_restrict_q; ctree_restrict_node   *)
(* and ctree_restrict_split), here inlined.                                  *)
(* ------------------------------------------------------------------------- *)

let P2CV_GTREE_RESTRICT =
  let node = prove
   (`!t0 t1 t2 t3 r. gtree_restrict (GtreeNode t0 t1 t2 t3) r =
       if gtr_isnil r then GtreePair GtreeEmpty (GtreeNode t0 t1 t2 t3)
       else let q = gtr_split4 r (GtrNil,GtrNil,GtrNil,GtrNil) in
            gtree_cons_pairs (GtreeNode t0 t1 t2 t3)
              (gtree_restrict t0 (FST q)) (gtree_restrict t1 (FST (SND q)))
              (gtree_restrict t2 (FST (SND (SND q))))
              (gtree_restrict t3 (SND (SND (SND q))))`,
    REWRITE_TAC[GTREE_RESTRICT_FO_NODE; gtree_restrict_q; LET_DEF;
                LET_END_DEF]) in
  end_itlist CONJ (node :: tl (CONJUNCTS GTREE_RESTRICT_FO));;

let P2CV_CTREE_RESTRICT = prove
 (`(!h t1 t2 t3 r. ctree_restrict h (CtreeNode t1 t2 t3) r =
      if ctr_isnil r then CtreePair (CtreeNode t1 t2 t3) CtreeEmpty
      else if h = 0 then ctree_leaf_pair_q t1 t2 t3 (ctr_decr3 t1 t2 t3 r)
      else let q = ctr_split3 r (CtrNil,CtrNil,CtrNil) in
           ctree_cons_pairs (ctree_restrict (h - 1) t1 (FST q))
             (ctree_restrict (h - 1) t2 (FST (SND q)))
             (ctree_restrict (h - 1) t3 (SND (SND q)))) /\
   (!h lf r. ctree_restrict h (CtreeLeaf lf) r =
      if ctr_isnil r then CtreePair (CtreeLeaf lf) CtreeEmpty
      else ctree_empty_pair) /\
   (!h r. ctree_restrict h CtreeEmpty r =
      if ctr_isnil r then CtreePair CtreeEmpty CtreeEmpty
      else ctree_empty_pair)`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [CTREE_RESTRICT_FO] THEN
  REWRITE_TAC[ctree_restrict_node; ctree_restrict_split; LET_DEF;
              LET_END_DEF]);;

(* ------------------------------------------------------------------------- *)
(* ctr_e_decr counts matches of a one-colour trace, gtree_sub t bs [e]:      *)
(* match_count_fn unfolded once, its predicate argument then applied.        *)
(* ------------------------------------------------------------------------- *)

let p2cv_bscase = define
 `(p2cv_bscase Bstack0 (a:num) b c = a) /\
  (p2cv_bscase (Bpush0 bs) a b c = b) /\
  (p2cv_bscase (Bpush1 bs) a b c = c)`;;

let p2cv_gsub1 = new_definition
 `p2cv_gsub1 t bs e =
    if e = Color0 then 0
    else if e = Color1 then (if gtree_mem t [Gskip] then 1 else 0)
    else if e = Color2 then
      (if gtree_mem t [Gpush] then 1 else 0) +
      p2cv_bscase bs 0 (if gtree_mem t [Gpop0] then 1 else 0)
                       (if gtree_mem t [Gpop1] then 1 else 0)
    else
      (if gtree_mem t [Gpush] then 1 else 0) +
      p2cv_bscase bs 0 (if gtree_mem t [Gpop1] then 1 else 0)
                       (if gtree_mem t [Gpop0] then 1 else 0)`;;

let P2CV_GSUB1 = prove
 (`!t bs e. gtree_sub t bs [e] = p2cv_gsub1 t bs e`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `bs:bit_stack` (cases "bit_stack")) THEN
  REWRITE_TAC[gtree_sub; match_count; match_count_fn; p2cv_gsub1;
              p2cv_bscase; case_bitstack]);;

let P2CV_CTR_E_DECR = prove
 (`!bs t e lf. ctr_e_decr bs t e lf = ctree_decr lf (p2cv_gsub1 t bs e)`,
  REWRITE_TAC[ctr_e_decr; P2CV_GSUB1]);;

(* ------------------------------------------------------------------------- *)
(* cfcbr1 g and cfcbr2 (ctree_cons_perm g), g : color->color given by its    *)
(* four values; cfcbr1's Eperm132 composite is then pointwise.               *)
(* ------------------------------------------------------------------------- *)

let PALETTE_ETA = prove
 (`!g:color->A c. palette (g Color0) (g Color1) (g Color2) (g Color3) c = g c`,
  GEN_TAC THEN MATCH_MP_TAC color_INDUCT THEN REWRITE_TAC[palette]);;

let p2cv_cbr2 = define
 `(p2cv_cbr2 g0 g1 g2 g3 [] = ctree_simple_leaf) /\
  (p2cv_cbr2 g0 g1 g2 g3 (CONS e et') =
     ctree_cons_e (palette g0 g1 g2 g3 e) (p2cv_cbr2 g0 g1 g2 g3 et'))`;;

let P2CV_CBR2 = prove
 (`!g et. cfcbr2 (ctree_cons_perm g) et =
          p2cv_cbr2 (g Color0) (g Color1) (g Color2) (g Color3) et`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[cfcbr2; p2cv_cbr2; CTREE_CONS_PERM_CLAUSES; PALETTE_ETA]);;

let p2cv_cbr1 = define
 `(p2cv_cbr1 g0 g1 g2 g3 [] = ctree_simple_leaf) /\
  (p2cv_cbr1 g0 g1 g2 g3 (CONS e et') =
     if palette g0 g1 g2 g3 e = Color0 then CtreeEmpty
     else if palette g0 g1 g2 g3 e = Color1
     then ctree_cons1 (p2cv_cbr1 g0 g1 g2 g3 et')
     else if palette g0 g1 g2 g3 e = Color2
     then ctree_cons2 (p2cv_cbr2 g0 g1 g2 g3 et')
     else ctree_cons2 (p2cv_cbr2 (permc Eperm132 g0) (permc Eperm132 g1)
                                 (permc Eperm132 g2) (permc Eperm132 g3) et'))`;;

let P2CV_CBR1 = prove
 (`!g et. cfcbr1 g et =
          p2cv_cbr1 (g Color0) (g Color1) (g Color2) (g Color3) et`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[cfcbr1; p2cv_cbr1; P2CV_CBR2; PALETTE_ETA]);;

(* ------------------------------------------------------------------------- *)
(* Definitions taking HD and TL of a list under the guard LENGTH l < 2, by   *)
(* clauses over the list's shape instead (no precondition).                  *)
(* ------------------------------------------------------------------------- *)

let p2cv_len2_tac tab defs =
  let lty = type_of tab in
  let ty = hd(snd(dest_type lty)) in
  let a = mk_var("a", ty) and b = mk_var("b", ty) in
  let t = mk_var("t", lty) and r = mk_var("rest", lty) in
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN a (X_CHOOSE_THEN t SUBST1_TAC))
    (ISPEC tab list_CASES) THEN
  REWRITE_TAC(defs @ [LENGTH; ARITH_RULE `0 < 2`]) THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN b (X_CHOOSE_THEN r SUBST1_TAC))
    (ISPEC t list_CASES) THEN
  REWRITE_TAC(defs @ [LENGTH; HD; TL;
                      ARITH_RULE `~(SUC (SUC n) < 2) /\ SUC 0 < 2`]);;

let P2CV_CPBRANCH = prove
 (`cpbranch [] = CtreeEmpty /\
   (!c. cpbranch [c] = CtreeEmpty) /\
   (!c0 c et. cpbranch (CONS c0 (CONS c et)) =
      if c = Color0 then CtreeEmpty
      else let p = edge_rot c in
           p2cv_cbr1 (permc p Color0) (permc p Color1) (permc p Color2)
                     (permc p Color3) et)`,
  REWRITE_TAC[cpbranch; P2CV_CBR1; LENGTH; HD; TL; LET_DEF; LET_END_DEF;
              ARITH_RULE `~(SUC (SUC n) < 2) /\ 0 < 2 /\ SUC 0 < 2`]);;

let p2cv_git_merge = define
 `(p2cv_git_merge [] (d:num) = []) /\
  (p2cv_git_merge [a] d = [a]) /\
  (p2cv_git_merge (CONS a (CONS b rest)) d =
     gtree_merge_line b a empty_gtree_pair rest d)`;;

let P2CV_GIT = prove
 (`(!d. gtree_init_table_fn 0 d = init_gtree_h1) /\
   (!h d. gtree_init_table_fn (SUC h) d =
          p2cv_git_merge (gtree_init_table_fn h (SUC d)) d)`,
  let lemma = prove
   (`!tab d. (if LENGTH tab < 2 then tab
              else gtree_merge_line (HD(TL tab)) (HD tab) empty_gtree_pair
                     (TL(TL tab)) d) = p2cv_git_merge tab d`,
    GEN_TAC THEN p2cv_len2_tac `tab:(gtree_pair)list` [p2cv_git_merge]) in
  REWRITE_TAC[gtree_init_table_fn; LET_DEF; LET_END_DEF; lemma]);;

let p2cv_cit_top = define
 `(p2cv_cit_top [] = CtreeEmpty) /\
  (p2cv_cit_top [a] = CtreeEmpty) /\
  (p2cv_cit_top (CONS a (CONS b rest)) =
     ctree_cons (ctree_prune_1 (ctree_pair_sub a T))
                (ctree_prune_2 (ctree_pair_sub b F))
                (ctree_prune_3 (ctree_pair_sub b T)))`;;

let P2CV_CTREE_INIT_TREE = prove
 (`!h. ctree_init_tree h =
       p2cv_cit_top (ITER (h - 1) ctree_merge_table (ctree_leaf_table h))`,
  let lemma = prove
   (`!tab. (if LENGTH tab < 2 then CtreeEmpty
            else ctree_cons (ctree_prune_1 (ctree_pair_sub (HD tab) T))
                   (ctree_prune_2 (ctree_pair_sub (HD(TL tab)) F))
                   (ctree_prune_3 (ctree_pair_sub (HD(TL tab)) T))) =
           p2cv_cit_top tab`,
    GEN_TAC THEN p2cv_len2_tac `tab:(ctree_pair)list` [p2cv_cit_top]) in
  REWRITE_TAC[ctree_init_tree; LET_DEF; LET_END_DEF; lemma]);;

(* ------------------------------------------------------------------------- *)
(* ctree_add_dyck: iteri_ctree's function argument is a partial application  *)
(* of ctree_add_dyck_fn; p2cv_adi n k is that iteration, a single recursion. *)
(* ------------------------------------------------------------------------- *)

let p2cv_adi = new_definition
 `p2cv_adi n k lf = iteri_ctree k (\m'. ctree_add_dyck_fn n (SUC m')) lf`;;

let P2CV_ADI = prove
 (`(!n lf. p2cv_adi n 0 lf = lf) /\
   (!n k lf. p2cv_adi n (SUC k) lf =
      if n = 0 then CtreeLeaf (p2cv_adi n k lf)
      else p2cv_adi (n - 1) (SUC (SUC k)) (p2cv_adi n k lf))`,
  CONJ_TAC THENL [REWRITE_TAC[p2cv_adi; iteri_ctree]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[p2cv_adi; iteri_ctree] THEN
  STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THEN
  REWRITE_TAC[ctree_add_dyck_fn; NOT_SUC; SUC_SUB1; iteri_ctree]);;

let P2CV_ADD_DYCK = prove
 (`!m n lf. ctree_add_dyck m n lf =
            if n = 0 then CtreeLeaf lf else p2cv_adi (n - 1) (SUC m) lf`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THEN
  REWRITE_TAC[ctree_add_dyck; ctree_add_dyck_fn; p2cv_adi; NOT_SUC;
              SUC_SUB1]);;

(* ------------------------------------------------------------------------- *)
(* Equations translated in place of definitions: the forms above,            *)
(* part2_eval.ml's first-order forms of gtr_match0..3, cpcolor0 and the      *)
(* point-free ctree_cons_e and ctree_sel, forms computing a recursive call   *)
(* once (CPADJ_CLAUSES, CTRBAND_CASES), and check_reducible without its      *)
(* existential.                                                              *)
(* ------------------------------------------------------------------------- *)

let p2cv_clauses th =
  let rec flat th =
    let th = SPEC_ALL th in
    if is_conj(concl th) then flat (CONJUNCT1 th) @ flat (CONJUNCT2 th)
    else [GEN_ALL th] in
  end_itlist CONJ (flat th);;

(* cfctr_ok with each conjunction of a clause's right side a conditional    *)
(* (cv_stdScript's conj_eq_if), so that its EL, HD and TL are evaluated only *)
(* under the LENGTH tests before them.                                       *)
let P2CV_CFCTR_OK =
  let guard th =
    GEN_ALL(CONV_RULE (RAND_CONV(PURE_REWRITE_CONV[CVAL_CONJ_EQ_IF]))
              (SPEC_ALL th)) in
  end_itlist CONJ (map guard (CONJUNCTS cfctr_ok));;

cval_auto_defs :=
  [P2CV_KTC; P2CV_GTREE_RESTRICT; P2CV_CTREE_RESTRICT; P2CV_CTR_E_DECR;
   P2CV_CBR1; P2CV_CBR2; P2CV_CPBRANCH; P2CV_GIT; P2CV_CTREE_INIT_TREE;
   P2CV_ADI; P2CV_ADD_DYCK;
   GTR_MATCH0_FO; GTR_MATCH1_FO; GTR_MATCH2_FO; GTR_MATCH3_FO;
   CPCOL_CLAUSES; CPCOLOR0_CPCOL; p2cv_clauses CTREE_CONS_E_CLAUSES;
   p2cv_clauses CTREE_SEL_CLAUSES; CPADJ_CLAUSES; CTRBAND_CASES;
   P2CV_CFCTR_OK; CHECK_REDUCIBLE_OPT] @ !cval_auto_defs;;

(* ------------------------------------------------------------------------- *)
(* Translation, callees first; a function with a precondition gets it by     *)
(* cval_trans_pre's route, its callers in turn.                              *)
(* ------------------------------------------------------------------------- *)

let p2cv_trans th =
  match cval_auto_trans_gen (Some "") th with
    Cval_total th -> th
  | Cval_partial(_, pre) -> pre;;

(* p2cv_adi (n, k, lf) calls itself at (n, k - 1) and (n - 1, k + 1): the    *)
(* measure 3n + k, the cv function's arguments being a tuple of cvals. Its   *)
(* precondition, from the nested call, holds by induction on that measure.   *)
let p2cv_adi_pre =
  cval_trans_pre_rec "" P2CV_ADI
    (cval_try_measures
      [`\x:cval#cval#cval. 3 * cval_sum_size (FST x) +
                           cval_sum_size (FST (SND x))`]);;

let P2CV_PRE_ADI = prove
 (`!n k lf. cval_pre_p2cv_adi n k lf`,
  SUBGOAL_THEN `!m n k lf. 3 * n + k < m ==> cval_pre_p2cv_adi n k lf`
    (fun th -> MESON_TAC[th; ARITH_RULE `x < x + 1`]) THEN
  INDUCT_TAC THEN REWRITE_TAC[LT] THEN REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[p2cv_adi_pre] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

cval_pre_add (EQT_INTRO (SPEC_ALL P2CV_PRE_ADI));;

(* cpcol's HD and TL are guarded by LENGTH tests: its precondition holds.    *)
let p2cv_cpcol_pre = p2cv_trans CPCOL_CLAUSES;;

let P2CV_PRE_CPCOL = prove
 (`!cp et. cval_pre_cpcol cp et`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN ONCE_REWRITE_TAC[p2cv_cpcol_pre] THEN
  REWRITE_TAC[NOT_CONS_NIL; CONS_11] THEN REPEAT STRIP_TAC THEN
  cval_unwind_tac THEN ASM_REWRITE_TAC[] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  DISJ_CASES_THEN2 SUBST1_TAC
    (X_CHOOSE_THEN `c1:color` (X_CHOOSE_THEN `t1:(color)list` SUBST1_TAC))
    (ISPEC `et:(color)list` list_CASES) THEN
  REWRITE_TAC[LENGTH; TL; NOT_CONS_NIL;
              ARITH_RULE `0 < 2 /\ 0 <= 1`] THEN
  DISJ_CASES_THEN2 SUBST1_TAC
    (X_CHOOSE_THEN `c2:color` (X_CHOOSE_THEN `t2:(color)list` SUBST1_TAC))
    (ISPEC `t1:(color)list` list_CASES) THEN
  REWRITE_TAC[LENGTH; TL; NOT_CONS_NIL;
              ARITH_RULE `SUC 0 < 2 /\ SUC 0 <= 1 /\ ~(SUC (SUC n) < 2) /\
                          ~(SUC (SUC n) <= 1)`]);;

cval_pre_add (EQT_INTRO (SPEC_ALL P2CV_PRE_CPCOL));;

let p2cv_cfmask1_pre = p2cv_trans cfmask1;;
let p2cv_cpadj_pre = p2cv_trans CPADJ_CLAUSES;;
let p2cv_cptriad_pre = p2cv_trans cptriad;;
let p2cv_ctrband_pre = p2cv_trans CTRBAND_CASES;;
let p2cv_valid_ctrm_pre = p2cv_trans valid_ctrm;;
let p2cv_cfctr_ok_pre = p2cv_trans P2CV_CFCTR_OK;;
let p2cv_cfctr_map_pre = p2cv_trans cfctr_map;;
let p2cv_cfctr_pre = p2cv_trans cfctr;;
let p2cv_contract_ctree_pre = p2cv_trans contract_ctree;;
let p2cv_kempe_tree_pre = p2cv_trans kempe_tree;;
let p2cv_check_reducible_pre = p2cv_trans CHECK_REDUCIBLE_OPT;;

let p2cv_translated =
  [p2cv_cfmask1_pre; p2cv_cpadj_pre; p2cv_cptriad_pre; p2cv_ctrband_pre;
   p2cv_valid_ctrm_pre; p2cv_cfctr_ok_pre; p2cv_cfctr_map_pre; p2cv_cfctr_pre;
   p2cv_contract_ctree_pre; p2cv_kempe_tree_pre; p2cv_check_reducible_pre];;
