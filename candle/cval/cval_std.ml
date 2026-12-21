(* ========================================================================= *)
(* The cval translator, part 8: translations of standard functions on        *)
(* pairs, options, sums and lists (HOL4's cv_stdScript.sml, in its order).   *)
(*                                                                           *)
(* Some functions are translated through rep theorems on the encodings (FST, *)
(* HD, MEM, MAP FST ..), some through a variant proved equal to them (MEM    *)
(* through cval_list_mem). A partial function's precondition cval_pre_<f> is *)
(* characterised by a theorem CVAL_PRE_<f> added with cval_pre_add, which    *)
(* rewrites the preconditions of later translations.                         *)
(*                                                                           *)
(* Adapted from HOL4's cv_stdScript.sml                                      *)
(* (src/num/theories/cv_compute/automation, BSD licence).                    *)
(* ========================================================================= *)

needs "candle/cval/cval_oneline.ml";;

(* ------------------------------------------------------------------------- *)
(* Pairs.                                                                    *)
(* ------------------------------------------------------------------------- *)

let CVAL_REP_FST = prove
 (`!(f_a:A->cval) (f_b:B->cval) v.
     f_a (FST v) = Cexp_fst (cval_from_pair f_a f_b v)`,
  REWRITE_TAC[cval_from_pair_def; cexp_fst_def]);;

let CVAL_REP_SND = prove
 (`!(f_a:A->cval) (f_b:B->cval) v.
     f_b (SND v) = Cexp_snd (cval_from_pair f_a f_b v)`,
  REWRITE_TAC[cval_from_pair_def; cexp_snd_def]);;

cval_rep_add "CVAL_REP_FST" CVAL_REP_FST;;
cval_rep_add "CVAL_REP_SND" CVAL_REP_SND;;

(* ------------------------------------------------------------------------- *)
(* Options: HOL4's THE and IS_SOME are cval_the and cval_is_some             *)
(* (candle/cval/cval_type.ml).                                               *)
(* ------------------------------------------------------------------------- *)

let CVAL_REP_THE = prove
 (`!(f_a:A->cval) v.
     ~(v = NONE) ==> f_a (cval_the v) = Cexp_snd (cval_from_option f_a v)`,
  GEN_TAC THEN MATCH_MP_TAC option_INDUCT THEN
  REWRITE_TAC[cval_from_option_def; cval_the_def; cexp_snd_def;
              distinctness "option"]);;

let CVAL_REP_IS_SOME = prove
 (`!(f_a:A->cval) v.
     cval_b2c (cval_is_some v) = Cexp_ispair (cval_from_option f_a v)`,
  GEN_TAC THEN MATCH_MP_TAC option_INDUCT THEN
  REWRITE_TAC[cval_from_option_def; cval_is_some_def; cexp_ispair_def;
              CVAL_B2C]);;

cval_rep_add "CVAL_REP_THE" CVAL_REP_THE;;
cval_rep_add "CVAL_REP_IS_SOME" CVAL_REP_IS_SOME;;

(* ------------------------------------------------------------------------- *)
(* Sums.                                                                     *)
(* ------------------------------------------------------------------------- *)

cval_trans cval_isl_def;;
cval_trans cval_isr_def;;

let cval_pre_OUTL_def = cval_trans_pre "" OUTL;;

let CVAL_PRE_OUTL = prove
 (`!x:A+B. cval_pre_OUTL x <=> cval_isl x`,
  MATCH_MP_TAC sum_INDUCT THEN
  REWRITE_TAC[cval_pre_OUTL_def; cval_isl_def; injectivity "sum";
              distinctness "sum"] THEN
  MESON_TAC[]);;

cval_pre_add CVAL_PRE_OUTL;;

let cval_pre_OUTR_def = cval_trans_pre "" OUTR;;

let CVAL_PRE_OUTR = prove
 (`!x:A+B. cval_pre_OUTR x <=> cval_isr x`,
  MATCH_MP_TAC sum_INDUCT THEN
  REWRITE_TAC[cval_pre_OUTR_def; cval_isr_def; injectivity "sum";
              distinctness "sum"] THEN
  MESON_TAC[]);;

cval_pre_add CVAL_PRE_OUTR;;

(* ------------------------------------------------------------------------- *)
(* Lists.                                                                    *)
(* ------------------------------------------------------------------------- *)

let CVAL_REP_HD = prove
 (`!(f_a:A->cval) v.
     ~(v = []) ==> f_a (HD v) = Cexp_fst (cval_from_list f_a v)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[NOT_CONS_NIL; HD; cval_from_list_def; cexp_fst_def]);;

let CVAL_REP_TL = prove
 (`!(f_a:A->cval) v.
     ~(v = []) ==> cval_from_list f_a (TL v) = Cexp_snd (cval_from_list f_a v)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[NOT_CONS_NIL; TL; cval_from_list_def; cexp_snd_def]);;

cval_rep_add "CVAL_REP_HD" CVAL_REP_HD;;
cval_rep_add "CVAL_REP_TL" CVAL_REP_TL;;

cval_trans NULL;;
cval_trans APPEND;;

let cval_pre_EL_def = cval_trans_pre "" EL;;

let CVAL_PRE_EL = prove
 (`!n (l:A list). cval_pre_EL n l <=> n < LENGTH l`,
  INDUCT_TAC THEN LIST_INDUCT_TAC THEN
  ONCE_REWRITE_TAC[cval_pre_EL_def] THEN
  ASM_REWRITE_TAC[NOT_SUC; ARITH_RULE `~(0 = SUC n)`; SUC_INJ; NOT_CONS_NIL;
                  LENGTH; TL; LT_0; LT_SUC; LT; FORALL_UNWIND_THM1;
                  FORALL_UNWIND_THM2] THEN
  MESON_TAC[]);;

cval_pre_add CVAL_PRE_EL;;

let cval_len_def = define
  `(cval_len [] n = n) /\
   (cval_len (CONS (h:A) t) n = cval_len t (n + 1))`;;

let CVAL_LENGTH_LEN = prove
 (`!l:A list. LENGTH l = cval_len l 0`,
  SUBGOAL_THEN `!(l:A list) n. cval_len l n = LENGTH l + n`
   (fun th -> REWRITE_TAC[th; ADD_CLAUSES]) THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[cval_len_def; LENGTH] THEN ARITH_TAC);;

cval_trans cval_len_def;;
cval_trans CVAL_LENGTH_LEN;;
cval_trans cval_rev_def;;
cval_trans CVAL_REVERSE_REV;;

(* HOL4's FRONT is partial (FRONT [] unspecified); HOL Light's BUTLAST is   *)
(* total (BUTLAST [] = []) and translated by its own definition.            *)
cval_trans BUTLAST;;

let CVAL_LAST_CONS = prove
 (`!(x:A) xs. LAST (CONS x xs) = match xs with [] -> x | _ -> LAST xs`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[LAST; NOT_CONS_NIL]);;

let cval_pre_LAST_def = cval_trans_pre "" CVAL_LAST_CONS;;

let CVAL_PRE_LAST = prove
 (`!xs:A list. cval_pre_LAST xs <=> ~(xs = [])`,
  LIST_INDUCT_TAC THEN
  ONCE_REWRITE_TAC[cval_pre_LAST_def] THEN
  ASM_MESON_TAC[NOT_CONS_NIL; CONS_11]);;

cval_pre_add CVAL_PRE_LAST;;

let cval_list_mem_def = define
  `(cval_list_mem (y:A) [] <=> F) /\
   (cval_list_mem y (CONS x xs) <=> if x = y then T else cval_list_mem y xs)`;;

cval_trans cval_list_mem_def;;

let CVAL_MEM_LIST_MEM = prove
 (`!(x:A) l. MEM x l <=> cval_list_mem x l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[MEM; cval_list_mem_def] THEN MESON_TAC[]);;

let CVAL_REP_MEM =
  let lemma = GEN_ALL(DISCH_ALL(REWRITE_RULE[cval_rep_def]
                (cval_rep_for [] `cval_list_mem (x:A) xs`))) in
  prove
   (`!p1 c1 (f_a:A->cval) x p2 c2 xs t_a.
       cval_rep p1 c1 f_a x /\ cval_rep p2 c2 (cval_from_list f_a) xs /\
       cval_from_to f_a t_a
       ==> cval_rep (p1 /\ p2) (cval_fn_cval_list_mem c1 c2) cval_b2c (MEM x xs)`,
    REWRITE_TAC[cval_rep_def; CVAL_MEM_LIST_MEM] THEN MESON_TAC[lemma]);;

cval_rep_add "CVAL_REP_MEM" CVAL_REP_MEM;;

(* HOL4's conj_eq_if and if_not, rewrites for an equation before its        *)
(* translation, not registered: x /\ y translates with the preconditions of *)
(* both sides, a conditional with y's under the guard x.                     *)
let CVAL_CONJ_EQ_IF = prove
 (`!x y. x /\ y <=> if x then y else F`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `x:bool` THEN REWRITE_TAC[]);;

let CVAL_IF_NOT = prove
 (`!b (x:A) y. (if ~b then x else y) = if b then y else x`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[]);;

let cval_replicate_acc_def = define
  `cval_replicate_acc n (x:A) acc =
     if n = 0 then acc else cval_replicate_acc (n - 1) x (CONS x acc)`;;

let CVAL_REPLICATE = prove
 (`!n (c:A). REPLICATE n c = cval_replicate_acc n c []`,
  SUBGOAL_THEN `!n (c:A) acc. cval_replicate_acc n c acc =
                              APPEND (REPLICATE n c) acc`
   (fun th -> REWRITE_TAC[th; APPEND_NIL]) THEN
  SUBGOAL_THEN `!n (c:A) acc. APPEND (REPLICATE n c) (CONS c acc) =
                              CONS c (APPEND (REPLICATE n c) acc)`
   ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[REPLICATE; APPEND]; ALL_TAC] THEN
  INDUCT_TAC THEN ONCE_REWRITE_TAC[cval_replicate_acc_def] THEN
  ASM_REWRITE_TAC[NOT_SUC; SUC_SUB1; REPLICATE; APPEND]);;

cval_trans cval_replicate_acc_def;;
cval_trans CVAL_REPLICATE;;

(* HOL4's ALOOKUP is total, returning an option; HOL Light's ASSOC is        *)
(* partial.                                                                  *)
let cval_pre_ASSOC_def = cval_trans_pre "" ASSOC;;

let CVAL_PRE_ASSOC = prove
 (`!a (l:(A#B)list). cval_pre_ASSOC a l <=> MEM a (MAP FST l)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ONCE_REWRITE_TAC[cval_pre_ASSOC_def] THEN
  ASM_REWRITE_TAC[MEM; MAP; NOT_CONS_NIL; CONS_11] THEN ASM_MESON_TAC[]);;

cval_pre_add CVAL_PRE_ASSOC;;

(* HOL4's ZIP is total (ZIP (l1,[]) = []); HOL Light's ZIP_DEF takes the     *)
(* HD and TL of the second list.                                             *)
let cval_pre_ZIP_def = cval_trans_pre "" ZIP_DEF;;

let CVAL_PRE_ZIP = prove
 (`!(l1:A list) (l2:B list). cval_pre_ZIP l1 l2 <=> LENGTH l1 <= LENGTH l2`,
  LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN
  ONCE_REWRITE_TAC[cval_pre_ZIP_def] THEN
  ASM_REWRITE_TAC[LENGTH; TL; NOT_CONS_NIL; CONS_11; LE_0; LE_SUC; LE;
                  NOT_SUC] THEN
  ASM_MESON_TAC[]);;

cval_pre_add CVAL_PRE_ZIP;;

(* HOL4's GENLIST is HOL Light's list_of_seq. *)
let cval_genlist_def = define
  `(cval_genlist i (f:num->A) 0 = []) /\
   (cval_genlist i f (SUC n) = CONS (f i) (cval_genlist (i + 1) f n))`;;

let CVAL_LIST_OF_SEQ_GENLIST = prove
 (`list_of_seq:(num->A)->num->A list = cval_genlist 0`,
  SUBGOAL_THEN `!n i (f:num->A). cval_genlist i f n = list_of_seq (\k. f (k + i)) n`
   (fun th -> REWRITE_TAC[FUN_EQ_THM; th; ADD_CLAUSES; ETA_AX]) THEN
  INDUCT_TAC THEN
  ASM_REWRITE_TAC[cval_genlist_def; LIST_OF_SEQ; CONS_11; o_DEF] THEN
  BETA_TAC THEN REWRITE_TAC[ADD_CLAUSES] THEN REPEAT GEN_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

cval_inline_add CVAL_LIST_OF_SEQ_GENLIST;;

cval_inline_add I_THM;;
cval_inline_add o_THM;;

let cval_map_fst_def = cval_define "cval_map_fst"
  `cval_map_fst cv =
     Cexp_if (Cexp_ispair cv)
       (Cexp_pair (Cexp_fst (Cexp_fst cv)) (cval_map_fst (Cexp_snd cv)))
       (Cexp_num 0)` None;;

cval_code_add cval_map_fst_def;;

let CVAL_REP_MAP_FST = prove
 (`!(f_a:A->cval) (f_b:B->cval) l.
     cval_from_list f_a (MAP FST l) =
     cval_map_fst (cval_from_list (cval_from_pair f_a f_b) l)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [cval_map_fst_def] THEN
  ASM_REWRITE_TAC[MAP; cval_from_list_def; cval_from_pair_def;
                  cexp_ispair_def; cexp_fst_def; cexp_snd_def; cexp_if_def]);;

cval_rep_add "CVAL_REP_MAP_FST" CVAL_REP_MAP_FST;;

let cval_map_snd_def = cval_define "cval_map_snd"
  `cval_map_snd cv =
     Cexp_if (Cexp_ispair cv)
       (Cexp_pair (Cexp_snd (Cexp_fst cv)) (cval_map_snd (Cexp_snd cv)))
       (Cexp_num 0)` None;;

cval_code_add cval_map_snd_def;;

let CVAL_REP_MAP_SND = prove
 (`!(f_a:A->cval) (f_b:B->cval) l.
     cval_from_list f_b (MAP SND l) =
     cval_map_snd (cval_from_list (cval_from_pair f_a f_b) l)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [cval_map_snd_def] THEN
  ASM_REWRITE_TAC[MAP; cval_from_list_def; cval_from_pair_def;
                  cexp_ispair_def; cexp_fst_def; cexp_snd_def; cexp_if_def]);;

cval_rep_add "CVAL_REP_MAP_SND" CVAL_REP_MAP_SND;;

(* ------------------------------------------------------------------------- *)
(* Numbers (not in HOL4's cv_stdScript.sml).                                 *)
(* ------------------------------------------------------------------------- *)

cval_trans FACT;;
