(* ========================================================================= *)
(* 4CT/cval/part1_cv_quiz.ml                                                 *)
(*                                                                           *)
(* The quiz tree (quiztree.ml) translated to cv code (candle/cval/cval.ml),  *)
(* for evaluation by Kernel.compute: a variant of quiztree_eval.ml giving    *)
(* the same theorem, the_quiz_tree = <its value>.  The translations of       *)
(* cfmask1, cpadj and cprsize are part2_cv.ml's.                             *)
(* ========================================================================= *)

needs "4CT/cval/part2_cv_pre.ml";;

(* ------------------------------------------------------------------------- *)
(* config_prog with its conjunction a conditional (cv_stdScript's            *)
(* conj_eq_if), so that LAST is evaluated only on a non-empty program.       *)
(* ------------------------------------------------------------------------- *)

let P1CV_CONFIG_PROG =
  GEN_ALL(CONV_RULE (RAND_CONV(PURE_REWRITE_CONV[CVAL_CONJ_EQ_IF]))
            (SPEC_ALL config_prog));;

(* ------------------------------------------------------------------------- *)
(* qzt_empty with its let-bound function mkn applied in place: a let binds   *)
(* a value, and a cv value is not a function.                                *)
(* ------------------------------------------------------------------------- *)

let P1CV_QZT_EMPTY =
  CONV_RULE (RAND_CONV (REWRITE_CONV[LET_DEF; LET_END_DEF] THENC
                        TOP_DEPTH_CONV BETA_CONV)) qzt_empty;;

cval_auto_defs := P1CV_CONFIG_PROG :: P1CV_QZT_EMPTY :: !cval_auto_defs;;

(* ------------------------------------------------------------------------- *)
(* Translation.                                                              *)
(* ------------------------------------------------------------------------- *)

(* The configurations' programs are config_progs: the invariant under which *)
(* the preconditions below hold, itself evaluated.                          *)
let p1cv_configs_ok = define
 `p1cv_configs_ok (cfs:(((cpstep)list#(num)list)#bool)list) =
    ALL (\x. config_prog (cfprog (FST x))) cfs`;;

let p1cv_config_prog_tr = p2cv_trans P1CV_CONFIG_PROG;;
let p1cv_configs_ok_tr = p2cv_trans p1cv_configs_ok;;
let p1cv_cpradius2_pre = p2cv_trans cpradius2;;
let p1cv_cfquiz_rec_pre = p2cv_trans cfquiz_rec;;
let p1cv_cfquiz_pre = p2cv_trans cfquiz;;
let p1cv_cfquiz_tree_rec_pre = p2cv_trans cfquiz_tree_rec;;
let p1cv_cfquiz_tree_pre = p2cv_trans cfquiz_tree;;

(* ------------------------------------------------------------------------- *)
(* The preconditions hold when every configuration's program is a           *)
(* config_prog: cpradius2's cpadj calls get masks of the ring's and the      *)
(* kernel's lengths (part2_cv_pre.ml), and cfquiz_rec's HD and TL come after *)
(* its LENGTH tests.                                                         *)
(* ------------------------------------------------------------------------- *)

let P1CV_CPADJ_KLENGTH = prove
 (`!cp mr mk. ALL config_step cp /\ LENGTH mk = cpksize cp
              ==> LENGTH(SND(cpadj (mr,mk) cp)) = cpksize cp`,
  LIST_INDUCT_TAC THENL [SIMP_TAC[cpadj; SND]; ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `h:cpstep` (cases "cpstep")) THEN
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `mk:(bool)list` list_CASES) THEN
  REWRITE_TAC[ALL; config_step; P2CV_CPKSIZE_CONS; distinctness "cpstep";
              cpadj; LET_DEF; LET_END_DEF; FST; SND; LENGTH; TL; NOT_SUC;
              GSYM NOT_SUC; SUC_INJ] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[LENGTH]);;

let P1CV_PRE_CPRADIUS2 = prove
 (`!i cp. config_prog cp ==> cval_pre_cpradius2 cp i`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[p1cv_cpradius2_pre] THEN
  REWRITE_TAC[GSYM NOT_SUC; SUC_INJ] THEN REPEAT STRIP_TAC THEN
  cval_unwind_tac THENL
   [ASM_SIMP_TAC[p2cv_cfmask1_pre; CONFIG_PROG_CUBIC];
    REWRITE_TAC[cfmask1; mask_pred1] THEN MATCH_MP_TAC P2CV_PRE_CPADJ THEN
    REWRITE_TAC[LENGTH_REPLICATE; LENGTH_MASK_PRED1_FROM] THEN
    ASM_MESON_TAC[config_prog; CONFIG_PROG_CUBIC; P2CV_CPRSIZE];
    REWRITE_TAC[cfmask1; mask_pred1; FST] THEN MATCH_MP_TAC P2CV_PRE_CPADJ THEN
    REWRITE_TAC[LENGTH_REPLICATE] THEN
    SUBGOAL_THEN `ALL config_step cp` ASSUME_TAC THENL
     [ASM_MESON_TAC[config_prog]; ASM_REWRITE_TAC[]] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[CONFIG_PROG_CUBIC; P2CV_CPRSIZE];
      MATCH_MP_TAC P1CV_CPADJ_KLENGTH THEN
      ASM_REWRITE_TAC[LENGTH_MASK_PRED1_FROM]];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let P1CV_PRE_CFQUIZ_REC = prove
 (`!cp qs. cval_pre_cfquiz_rec cp qs`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN
  ONCE_REWRITE_TAC[p1cv_cfquiz_rec_pre] THEN
  REWRITE_TAC[NOT_CONS_NIL; distinctness "list"; CONS_11] THEN
  p2cv_list3_tac `qs:(bool#num#question)list` THEN
  REWRITE_TAC[LENGTH; TL; NOT_CONS_NIL;
              ARITH_RULE `0 < 2 /\ SUC 0 < 2 /\ ~(SUC(SUC n) < 2) /\
                          0 < 3 /\ SUC 0 < 3 /\ SUC(SUC 0) < 3 /\
                          ~(SUC(SUC(SUC n)) < 3)`] THEN
  REPEAT STRIP_TAC THEN cval_unwind_tac THEN ASM_REWRITE_TAC[]);;

let P1CV_PRE_CFQUIZ = prove
 (`!cf. config_prog (cfprog cf) ==> cval_pre_cfquiz cf`,
  REWRITE_TAC[p1cv_cfquiz_pre] THEN REPEAT STRIP_TAC THEN
  cval_unwind_tac THEN
  ASM_SIMP_TAC[P1CV_PRE_CPRADIUS2; CONFIG_PROG_CUBIC; P1CV_PRE_CFQUIZ_REC]);;

let P1CV_PRE_CFQUIZ_TREE = prove
 (`!cfs. p1cv_configs_ok cfs ==> cval_pre_cfquiz_tree cfs`,
  REWRITE_TAC[p1cv_configs_ok; p1cv_cfquiz_tree_pre] THEN
  SUBGOAL_THEN
   `!cfs qt. ALL (\x. config_prog (cfprog (FST x))) cfs
             ==> cval_pre_cfquiz_tree_rec qt cfs`
   (fun th -> REWRITE_TAC[th]) THEN
  LIST_INDUCT_TAC THEN GEN_TAC THEN
  ONCE_REWRITE_TAC[p1cv_cfquiz_tree_rec_pre] THEN
  REWRITE_TAC[ALL; NOT_CONS_NIL; distinctness "list"; CONS_11] THEN
  REPEAT STRIP_TAC THEN cval_unwind_tac THEN
  ASM_SIMP_TAC[P1CV_PRE_CFQUIZ]);;

(* ------------------------------------------------------------------------- *)
(* The value of the_quiz_tree: its configurations unfolded, cfquiz_tree      *)
(* evaluated, the preconditions left by cval_eval proved (cfquiz_tree's by   *)
(* P1CV_PRE_CFQUIZ_TREE from p1cv_configs_ok, the others evaluated).         *)
(* ------------------------------------------------------------------------- *)

let rec p1cv_prove tm =
  let th = cval_eval tm in
  let th = if is_imp(concl th) then MP th (p1cv_discharge(lhand(concl th)))
           else th in
  EQT_ELIM th
and p1cv_discharge p =
  if is_conj p then CONJ (p1cv_discharge(lhand p)) (p1cv_discharge(rand p))
  else match strip_comb p with
         Const("cval_pre_cfquiz_tree",_), [cfs] ->
           MP (SPEC cfs P1CV_PRE_CFQUIZ_TREE)
              (p1cv_prove(mk_comb(`p1cv_configs_ok`, cfs)))
       | _ -> p1cv_prove p;;

let P1CV_THE_QUIZ_TREE_VALUE =
  let unf = (REWRITE_CONV[the_configs; the_configs_sym] THENC
             PURE_REWRITE_CONV (cf_definitions())) (rhs(concl the_quiz_tree)) in
  let th0 = cval_eval (rhs(concl unf)) in
  let th1 = if is_imp(concl th0) then MP th0 (p1cv_discharge(lhand(concl th0)))
            else th0 in
  TRANS the_quiz_tree (TRANS unf th1);;
