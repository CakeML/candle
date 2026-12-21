(* ========================================================================= *)
(* 4CT/cval/part2_cv_pre.ml                                                  *)
(*                                                                           *)
(* The preconditions of part2_cv.ml's translation of check_reducible: they   *)
(* hold for every configuration whose program is cubic,                      *)
(*   P2CV_PRE_CHECK_REDUCIBLE: !cf. cubic_prog (cfprog cf)                   *)
(*                                  ==> cval_pre_check_reducible cf.         *)
(* Each comes from the lengths of the masks: cfctr_ok tests them before it   *)
(* takes their elements; cfctr_map, ctrband and cpadj take elements of masks *)
(* whose lengths follow the program (ctrmsize, p2cv_rsize, cpksize), and     *)
(* cpadj is reached only when cfctr succeeds, hence on a config_prog.        *)
(* ========================================================================= *)

needs "4CT/cval/part2_cv.ml";;

(* ------------------------------------------------------------------------- *)
(* Lists by their first three elements.                                      *)
(* ------------------------------------------------------------------------- *)

let P2CV_LIST3_CASES = prove
 (`!l:A list. l = [] \/ (?a. l = [a]) \/ (?a b. l = [a; b]) \/
              (?a b c t. l = CONS a (CONS b (CONS c t)))`,
  let split v a t =
    DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN a (X_CHOOSE_THEN t SUBST1_TAC))
      (ISPEC v list_CASES) THEN
    REWRITE_TAC[NOT_CONS_NIL; distinctness "list"; CONS_11] in
  GEN_TAC THEN split `l:A list` `a:A` `t1:A list` THEN
  split `t1:A list` `b:A` `t2:A list` THEN
  split `t2:A list` `c:A` `t3:A list` THEN MESON_TAC[]);;

let p2cv_list3_tac tm =
  REPEAT_TCL DISJ_CASES_THEN (REPEAT_TCL CHOOSE_THEN SUBST1_TAC)
    (ISPEC tm P2CV_LIST3_CASES);;

let P2CV_TL_LEN = prove
 (`(!l:A list. TL(TL l) = [] ==> LENGTH l <= 2) /\
   (!l:A list. TL l = [] ==> LENGTH l <= 1) /\
   (!l:A list. l = [] ==> LENGTH l <= 0)`,
  REPEAT CONJ_TAC THEN GEN_TAC THEN p2cv_list3_tac `l:A list` THEN
  REWRITE_TAC[LENGTH; TL; NOT_CONS_NIL] THEN REPEAT STRIP_TAC THEN ARITH_TAC);;

let P2CV_LENGTH_TL = prove
 (`(!l:A list. 1 <= LENGTH l ==> LENGTH(TL l) = LENGTH l - 1) /\
   (!l:A list. 2 <= LENGTH l ==> LENGTH(TL(TL l)) = LENGTH l - 2) /\
   (!l:A list. 3 <= LENGTH l ==> LENGTH(TL(TL(TL l))) = LENGTH l - 3) /\
   (!l (x:A). LENGTH(if l = [] then [] else CONS x (TL l)) = LENGTH l)`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN p2cv_list3_tac `l:A list` THEN
  REWRITE_TAC[LENGTH; TL; NOT_CONS_NIL] THEN ARITH_TAC);;

(* An assumption TL l = [] or l = [] against a length bound on l. *)
let p2cv_tl_len_tac =
  REPEAT(FIRST (map (fun th -> FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP th))
                    (CONJUNCTS P2CV_TL_LEN))) THEN
  ASM_ARITH_TAC;;

(* ------------------------------------------------------------------------- *)
(* cfctr_ok and cfctr_map.                                                   *)
(* ------------------------------------------------------------------------- *)

let P2CV_PRE_CFCTR_OK = prove
 (`!cp mr mc. cval_pre_cfctr_ok mr mc cp`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  p2cv_list3_tac `mr:(bool)list` THEN p2cv_list3_tac `mc:(bool)list` THEN
  ONCE_REWRITE_TAC[p2cv_cfctr_ok_pre] THEN
  REWRITE_TAC[NOT_CONS_NIL; distinctness "list"; CONS_11; LENGTH; HD; TL;
              NOT_SUC] THEN
  REPEAT STRIP_TAC THEN cval_unwind_tac THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

let P2CV_PRE_CFCTR_MAP = prove
 (`!cp mr mc. cfctr_ok mr mc cp ==> cval_pre_cfctr_map mr mc cp`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[p2cv_cfctr_map_pre] THEN
  REWRITE_TAC[NOT_CONS_NIL; distinctness "list"; CONS_11] THEN
  STRUCT_CASES_TAC(ISPEC `h:cpstep` (cases "cpstep")) THEN
  ASM_CASES_TAC `t:(cpstep)list = []` THEN
  p2cv_list3_tac `mr:(bool)list` THEN p2cv_list3_tac `mc:(bool)list` THEN
  ASM_REWRITE_TAC[cfctr_ok; distinctness "cpstep"; injectivity "cpstep";
                  LET_DEF; LET_END_DEF; LENGTH; HD; TL; NOT_CONS_NIL] THEN
  REPEAT STRIP_TAC THEN cval_unwind_tac THEN
  RULE_ASSUM_TAC(REWRITE_RULE[distinctness "cpstep"; injectivity "cpstep"]) THEN
  cval_unwind_tac THEN ASM_REWRITE_TAC[] THEN
  FIRST [ASM_ARITH_TAC;
         FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let P2CV_CFCTR_SOME = prove
 (`!mr mc cp x. cfctr mr mc cp = SOME x ==> cfctr_ok mr mc cp`,
  REWRITE_TAC[cfctr] THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[distinctness "option"]);;

(* ------------------------------------------------------------------------- *)
(* ctrband, on a mask as long as ctrmsize asks.                              *)
(* ------------------------------------------------------------------------- *)

let P2CV_PRE_CTRBAND = prove
 (`!cp cm. ctrmsize cp <= LENGTH cm ==> cval_pre_ctrband cm cp`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[p2cv_ctrband_pre] THEN
  REWRITE_TAC[NOT_CONS_NIL; distinctness "list"; CONS_11] THEN
  STRUCT_CASES_TAC(ISPEC `h:cpstep` (cases "cpstep")) THEN
  ASM_CASES_TAC `t:(cpstep)list = []` THEN
  p2cv_list3_tac `cm:(bool)list` THEN
  ASM_REWRITE_TAC[ctrmsize; distinctness "cpstep"; injectivity "cpstep";
                  LENGTH; HD; TL; NOT_CONS_NIL] THEN
  REPEAT STRIP_TAC THEN cval_unwind_tac THEN
  RULE_ASSUM_TAC(REWRITE_RULE[distinctness "cpstep"; injectivity "cpstep"]) THEN
  cval_unwind_tac THEN RULE_ASSUM_TAC(REWRITE_RULE[LENGTH]) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST [ASM_ARITH_TAC;
         FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[LENGTH; ctrmsize] THEN
         ASM_ARITH_TAC;
         p2cv_tl_len_tac]);;

(* ------------------------------------------------------------------------- *)
(* cpadj, on masks of the lengths of the ring (p2cv_rsize) and the kernel    *)
(* (cpksize) of a program of R, Y and H steps.                               *)
(* ------------------------------------------------------------------------- *)

let P2CV_RSIZE_GE2 = prove
 (`!cp. 2 <= p2cv_rsize cp`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[p2cv_rsize] THEN
  REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

let P2CV_CPKSIZE_CONS = prove
 (`cpksize [] = 0 /\
   (!s t. cpksize (CONS s t) = if s = CpH then SUC(cpksize t) else cpksize t)`,
  REWRITE_TAC[cpksize; FILTER; LENGTH] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[LENGTH]);;

let P2CV_CPADJ_LENGTH = prove
 (`!cp. ALL config_step cp ==> !cm. LENGTH(FST(cpadj cm cp)) = p2cv_rsize cp`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[cpadj; LENGTH; p2cv_rsize] THEN ARITH_TAC; ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `h:cpstep` (cases "cpstep")) THEN
  REWRITE_TAC[ALL; config_step; cpadj; p2cv_rsize; distinctness "cpstep";
              LET_DEF; LET_END_DEF; LENGTH; LENGTH_ROT_LIST; P2CV_LENGTH_TL;
              ADD_CLAUSES] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[P2CV_LENGTH_TL; P2CV_RSIZE_GE2] THEN
  MP_TAC(SPEC `t:(cpstep)list` P2CV_RSIZE_GE2) THEN ARITH_TAC);;

(* An assumption saying FST(cpadj cm t), or its TL, is empty, against        *)
(* P2CV_CPADJ_LENGTH under ALL config_step t.                                *)
let p2cv_cpadj_ne_tac =
  FIRST (map (fun th -> FIRST_X_ASSUM(fun a ->
           MP_TAC(MATCH_MP th a) THEN ASM_SIMP_TAC[P2CV_CPADJ_LENGTH] THEN
           ASM_ARITH_TAC))
         (CONJUNCTS P2CV_TL_LEN));;

let P2CV_PRE_CPADJ = prove
 (`!cp mr mk. ALL config_step cp /\ LENGTH mr = p2cv_rsize cp /\
              LENGTH mk = cpksize cp ==> cval_pre_cpadj (mr,mk) cp`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[p2cv_cpadj_pre] THEN
  REWRITE_TAC[NOT_CONS_NIL; distinctness "list"; CONS_11; FST; SND] THENL
   [p2cv_list3_tac `mr:(bool)list` THEN
    REWRITE_TAC[LENGTH; TL; NOT_CONS_NIL; p2cv_rsize] THEN ARITH_TAC;
    ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `h:cpstep` (cases "cpstep")) THEN
  p2cv_list3_tac `mr:(bool)list` THEN p2cv_list3_tac `mk:(bool)list` THEN
  REWRITE_TAC[ALL; config_step; p2cv_rsize; P2CV_CPKSIZE_CONS;
              distinctness "cpstep"; injectivity "cpstep"; LENGTH; HD; TL;
              NOT_CONS_NIL; APPEND_EQ_NIL; ADD_CLAUSES; FST; SND] THEN
  ASSUME_TAC(SPEC `t:(cpstep)list` P2CV_RSIZE_GE2) THEN
  REPEAT STRIP_TAC THEN cval_unwind_tac THEN
  RULE_ASSUM_TAC(REWRITE_RULE[distinctness "cpstep"; injectivity "cpstep"]) THEN
  cval_unwind_tac THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LENGTH; TL; NOT_CONS_NIL; distinctness "list"]) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST [ASM_ARITH_TAC;
         FIRST_X_ASSUM MATCH_MP_TAC THEN
         ASM_REWRITE_TAC[LENGTH; LENGTH_ROTR_LIST; HD; TL] THEN ASM_ARITH_TAC;
         p2cv_cpadj_ne_tac]);;

(* ------------------------------------------------------------------------- *)
(* cptriad, valid_ctrm, contract_ctree and check_reducible.                  *)
(* ------------------------------------------------------------------------- *)

let P2CV_PRE_CPTRIAD = prove
 (`!n cp ccm. config_prog cp ==> cval_pre_cptriad ccm cp n`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[p2cv_cptriad_pre] THEN
  REWRITE_TAC[GSYM NOT_SUC; SUC_INJ] THEN REPEAT STRIP_TAC THEN
  cval_unwind_tac THEN
  FIRST [REWRITE_TAC[p2cv_cfmask1_pre] THEN ASM_MESON_TAC[CONFIG_PROG_CUBIC];
         REWRITE_TAC[cfmask1; mask_pred1] THEN MATCH_MP_TAC P2CV_PRE_CPADJ THEN
         REWRITE_TAC[LENGTH_REPLICATE; LENGTH_MASK_PRED1_FROM] THEN
         ASM_MESON_TAC[config_prog; CONFIG_PROG_CUBIC; P2CV_CPRSIZE];
         ASM_MESON_TAC[]]);;

let P2CV_PRE_VALID_CTRM = prove
 (`!cm cp. config_prog cp /\ ctrmsize cp <= LENGTH cm
           ==> cval_pre_valid_ctrm cm cp`,
  REWRITE_TAC[p2cv_valid_ctrm_pre] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[P2CV_PRE_CTRBAND; P2CV_PRE_CPTRIAD]);;

let P2CV_PRE_CONTRACT_CTREE = prove
 (`!cf. cubic_prog (cfprog cf) ==> cval_pre_contract_ctree cf`,
  REWRITE_TAC[p2cv_contract_ctree_pre; p2cv_cfctr_pre; P2CV_PRE_CFCTR_OK] THEN
  REPEAT STRIP_TAC THEN cval_unwind_tac THEN ASM_REWRITE_TAC[] THEN
  FIRST [ASM_MESON_TAC[P2CV_PRE_CFCTR_MAP];
         MATCH_MP_TAC P2CV_PRE_VALID_CTRM THEN
         REWRITE_TAC[cfcontract_mask; SIZE_CTRMASK; LE_REFL] THEN
         ASM_MESON_TAC[CFCTR_CONFIG_PROG; P2CV_CFCTR_SOME]]);;

let P2CV_PRE_CHECK_REDUCIBLE = prove
 (`!cf. cubic_prog (cfprog cf) ==> cval_pre_check_reducible cf`,
  SIMP_TAC[p2cv_check_reducible_pre; P2CV_PRE_CONTRACT_CTREE;
           p2cv_kempe_tree_pre]);;
