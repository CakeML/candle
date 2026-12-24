(* ========================================================================= *)
(* The cval translator: machine words (:N word of Library/words.ml).         *)
(*                                                                           *)
(* A word is encoded as the number val w. The rep theorems below translate   *)
(* HOL Light's word operations; a width (dimindex(:N), 2 EXP dimindex(:N))   *)
(* in a rep theorem is a closed argument of Cexp_num, which the translator   *)
(* evaluates at the concrete width (cval_eval_where_needed_conv).            *)
(*                                                                           *)
(* Adapted from HOL4's cv_typeScript.sml and cv_primScript.sml               *)
(* (src/num/theories/cv_compute/automation, BSD licence).                    *)
(* ========================================================================= *)

needs "Library/words.ml";;
needs "candle/cval/cval.ml";;

(* ------------------------------------------------------------------------- *)
(* The encoding.                                                             *)
(* ------------------------------------------------------------------------- *)

let cval_from_word_def = new_definition
  `cval_from_word (w:N word) = Cexp_num (val w)`;;

let cval_to_word_def = new_definition
  `cval_to_word (v:cval) = word (cval_c2n v):N word`;;

let CVAL_FROM_TO_WORD = prove
 (`cval_from_to (cval_from_word:N word->cval) cval_to_word`,
  REWRITE_TAC[cval_from_to_def; cval_from_word_def; cval_to_word_def;
              cval_c2n_def; WORD_VAL]);;

let CVAL_FROM_WORD_WORD = prove
 (`!n. cval_from_word (word n:N word) = Cexp_num (n MOD 2 EXP dimindex(:N))`,
  REWRITE_TAC[cval_from_word_def; VAL_WORD]);;

cval_from_to_add "word" CVAL_FROM_TO_WORD;;

cval_from_clauses := !cval_from_clauses @ [CVAL_FROM_WORD_WORD; DIMINDEX_CLAUSES];;

cval_to_add [cval_to_word_def];;

(* The acceptance test of words (candle/cval/cval_literal.ml), one constant  *)
(* for each width.                                                           *)
let CVAL_ACCEPT_WORD = prove
 (`!v m. m = 2 EXP dimindex(:N)
         ==> cval_c2b (Cexp_if (Cexp_ispair v) (Cexp_num 0)
                               (Cexp_less v (Cexp_num m)))
         ==> ?x:N word. cval_from_word x = v`,
  REWRITE_TAC[CVAL_C2B_LESS] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `word n:N word` THEN
  REWRITE_TAC[CVAL_FROM_WORD_WORD] THEN ASM_MESON_TAC[MOD_LT]);;

cval_accept_hooks := (fun ty ->
  match (try dest_type ty with Failure _ -> "", []) with
    "word", [n] when not (is_vartype n) ->
      let v = `v:cval` in
      let th = SPEC v (INST_TYPE [n,`:N`] CVAL_ACCEPT_WORD) in
      let size = cval_closed_eval_conv
                   (subst [mk_comb(`dimindex:(N->bool)->num`, `(:N)`),
                           `d:num`] `2 EXP d` |> inst [n,`:N`]) in
      let th = MP (SPEC (rand(concl size)) (GEN `m:num` (SPEC_ALL th))) (SYM size) in
      incr cval_accept_count;
      let k = mk_var("cval_accept_word_" ^ string_of_int !cval_accept_count,
                     `:cval->cval`) in
      let def = SPEC_ALL(new_definition
        (mk_eq(mk_comb(k, v), rand(fst(dest_imp(concl th)))))) in
      Some(def, GEN v (CONV_RULE (LAND_CONV(RAND_CONV(REWR_CONV(SYM def)))) th))
  | _ -> None) :: !cval_accept_hooks;;

(* ------------------------------------------------------------------------- *)
(* Widths (HOL4's cv_rep_dimindex): dimindex(:N) stays a closed argument of  *)
(* Cexp_num, evaluated once N is concrete.                                   *)
(* ------------------------------------------------------------------------- *)

let CVAL_REP_DIMINDEX = prove
 (`Cexp_num (dimindex(:N)) = Cexp_num (dimindex(:N))`,
  REWRITE_TAC[]);;

cval_rep_add "CVAL_REP_DIMINDEX" CVAL_REP_DIMINDEX;;

(* ------------------------------------------------------------------------- *)
(* Lemmas.                                                                   *)
(* ------------------------------------------------------------------------- *)

let CVAL_WORD_MSB_DIV = prove
 (`!w:N word.
     val w DIV (2 EXP dimindex(:N) DIV 2) = bitval(bit (dimindex(:N) - 1) w)`,
  GEN_TAC THEN MP_TAC(ISPEC `w:N word` VAL_BOUND) THEN
  REWRITE_TAC[MSB_VAL; bitval] THEN
  SUBGOAL_THEN `?k. dimindex(:N) = SUC k` (CHOOSE_THEN SUBST1_TAC) THENL
   [MESON_TAC[num_CASES; DIMINDEX_NONZERO]; ALL_TAC] THEN
  SIMP_TAC[EXP; DIV_MULT; ARITH_EQ; SUC_SUB1] THEN
  SPEC_TAC(`val(w:N word)`,`v:num`) THEN GEN_TAC THEN DISCH_TAC THEN
  COND_CASES_TAC THENL
   [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `v - 2 EXP k` THEN ASM_ARITH_TAC;
    MATCH_MP_TAC DIV_LT THEN ASM_ARITH_TAC]);;

let CVAL_B2C_BITVAL = prove
 (`!b. cval_b2c b = Cexp_num (bitval b)`,
  REWRITE_TAC[CVAL_B2C; bitval; ONE]);;

(* ------------------------------------------------------------------------- *)
(* Conversions (HOL4's cv_rep_word_w2n, cv_rep_word_n2w, cv_rep_word_w2w,   *)
(* cv_inline_word_sw2sw, cv_inline_w2i).                                     *)
(* ------------------------------------------------------------------------- *)

let CVAL_REP_WORD_VAL = prove
 (`!w:N word. Cexp_num (val w) = cval_from_word w`,
  REWRITE_TAC[cval_from_word_def]);;

let CVAL_REP_WORD_WORD = prove
 (`!n. cval_from_word (word n:N word) =
       Cexp_mod (Cexp_num n) (Cexp_num (2 EXP dimindex(:N)))`,
  REWRITE_TAC[cval_from_word_def; VAL_WORD; cexp_mod_def]);;

let CVAL_REP_WORD_ZX = prove
 (`!w:M word. cval_from_word (word_zx w:N word) =
              Cexp_mod (cval_from_word w) (Cexp_num (2 EXP dimindex(:N)))`,
  REWRITE_TAC[cval_from_word_def; VAL_WORD_ZX_GEN; cexp_mod_def]);;

let CVAL_WORD_UINT_MAX_NOT = prove
 (`word_UINT_MAX:N word = word_not(word 0)`,
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_UINT_MAX; VAL_WORD_NOT; VAL_WORD_0; SUB_0]);;

let CVAL_INLINE_WORD_SX = prove
 (`!w:M word.
     (word_sx w:N word) =
     LET (\v. word_add (if bit (dimindex(:M) - 1) v
                        then word_shl word_UINT_MAX (dimindex(:M))
                        else word 0)
                       (word_zx v)) w`,
  GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF; WORD_SX_ZX_GEN] THEN
  COND_CASES_TAC THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES; WORD_NEG_0; WORD_SHL_0; WORD_OR_0;
                  WORD_ADD_0; WORD_NEG_1; CVAL_WORD_UINT_MAX_NOT] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC WORD_ADD_OR THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_AND; BIT_WORD_SHL; BIT_WORD_ZX;
              BIT_WORD_0] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `dimindex(:M) <= i` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[BIT_TRIVIAL]);;

let CVAL_INLINE_IVAL = prove
 (`!w:N word.
     ival w = LET (\v. if bit (dimindex(:N) - 1) v then --(&(val(word_neg v)))
                       else &(val v)) w`,
  GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF; ival; MSB_VAL; GSYM NOT_LT] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[VAL_WORD_NEG_CASES] THEN
  MP_TAC(ISPEC `w:N word` VAL_BOUND) THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(val(w:N word) = 0)` (fun th -> REWRITE_TAC[th]) THENL
   [MP_TAC(SPECL [`dimindex(:N) - 1`; `2`] EXP_LT_0) THEN
    REWRITE_TAC[ARITH_EQ] THEN ASM_ARITH_TAC;
    ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; LT_IMP_LE; INT_OF_NUM_POW] THEN
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Arithmetic (HOL4's cv_rep_word_add .. cv_rep_word_mod). HOL Light's      *)
(* word_udiv and word_umod are HOL4's word_div and word_mod; both divide by *)
(* 0 as DIV and MOD do (m DIV 0 = 0, m MOD 0 = m).                          *)
(* ------------------------------------------------------------------------- *)

let cval_word_sub_def = new_definition
  `cval_word_sub x y d =
     Cexp_if (Cexp_less x y) (Cexp_sub (Cexp_add x d) y) (Cexp_sub x y)`;;

let CVAL_REP_WORD_ARITH = prove
 (`(!w1 w2:N word. cval_from_word (word_add w1 w2) =
      Cexp_mod (Cexp_add (cval_from_word w1) (cval_from_word w2))
               (Cexp_num (2 EXP dimindex(:N)))) /\
   (!w1 w2:N word. cval_from_word (word_sub w1 w2) =
      cval_word_sub (cval_from_word w1) (cval_from_word w2)
                    (Cexp_num (2 EXP dimindex(:N)))) /\
   (!w:N word. cval_from_word (word_neg w) =
      cval_word_sub (Cexp_num 0) (cval_from_word w)
                    (Cexp_num (2 EXP dimindex(:N)))) /\
   (!w1 w2:N word. cval_from_word (word_mul w1 w2) =
      Cexp_mod (Cexp_mul (cval_from_word w1) (cval_from_word w2))
               (Cexp_num (2 EXP dimindex(:N)))) /\
   (!w1 w2:N word. cval_from_word (word_udiv w1 w2) =
      Cexp_div (cval_from_word w1) (cval_from_word w2)) /\
   (!w1 w2:N word. cval_from_word (word_umod w1 w2) =
      Cexp_mod (cval_from_word w1) (cval_from_word w2))`,
  REWRITE_TAC[cval_from_word_def; cval_word_sub_def; CVAL_IF; CVAL_LESS;
              CVAL_C2B_B2C; cexp_add_def; cexp_sub_def; cexp_mul_def;
              cexp_div_def; cexp_mod_def; CVAL_INJ;
              VAL_WORD_ADD; VAL_WORD_SUB_CASES; VAL_WORD_NEG_CASES;
              VAL_WORD_MUL; VAL_WORD_UDIV; VAL_WORD_UMOD] THEN
  REPEAT STRIP_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(ISPEC t VAL_BOUND))
            [`w:N word`; `w1:N word`; `w2:N word`] THEN
  REPEAT COND_CASES_TAC THEN REWRITE_TAC[CVAL_INJ] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The most significant bit, UINT_MAX, shifts, rotations (HOL4's            *)
(* cv_rep_word_msb, cv_rep_word_uint_max, cv_rep_word_lsl, cv_rep_word_lsr, *)
(* word_asr_add, cv_inline_word_ror). HOL Light's word_msb is              *)
(* bit (dimindex(:N) - 1); its shifts by n >= dimindex(:N) give 0 (word_shl, *)
(* word_ushr) or the sign (word_ishr), as HOL4's.                          *)
(* ------------------------------------------------------------------------- *)

let CVAL_REP_WORD_MSB = prove
 (`!w:N word. cval_b2c (bit (dimindex(:N) - 1) w) =
              Cexp_div (cval_from_word w) (Cexp_num (2 EXP dimindex(:N) DIV 2))`,
  REWRITE_TAC[cval_from_word_def; cexp_div_def; CVAL_WORD_MSB_DIV;
              CVAL_B2C_BITVAL]);;

let CVAL_REP_WORD_UINT_MAX = prove
 (`cval_from_word (word_UINT_MAX:N word) = Cexp_num (2 EXP dimindex(:N) - 1)`,
  REWRITE_TAC[cval_from_word_def; VAL_WORD_UINT_MAX]);;

let CVAL_REP_WORD_SHL = prove
 (`!w:N word n. cval_from_word (word_shl w n) =
      Cexp_mod (Cexp_mul (cval_from_word w) (cval_exp (Cexp_num 2) (Cexp_num n)))
               (Cexp_num (2 EXP dimindex(:N)))`,
  REWRITE_TAC[cval_from_word_def; cval_exp_def; cval_c2n_def; cexp_mul_def;
              cexp_mod_def; VAL_WORD_SHL] THEN
  REWRITE_TAC[MULT_SYM]);;

let CVAL_REP_WORD_USHR = prove
 (`!w:N word n. cval_from_word (word_ushr w n) =
      LET (\k. Cexp_if (Cexp_less k (Cexp_num (dimindex(:N))))
                 (Cexp_div (cval_from_word w) (cval_exp (Cexp_num 2) k))
                 (Cexp_num 0))
          (Cexp_num n)`,
  REWRITE_TAC[cval_from_word_def; LET_DEF; LET_END_DEF; cval_exp_def;
              cval_c2n_def; cexp_div_def; CVAL_IF; CVAL_LESS; CVAL_C2B_B2C;
              VAL_WORD_USHR] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[CVAL_INJ] THEN
  MATCH_MP_TAC DIV_LT THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP dimindex(:N)` THEN
  REWRITE_TAC[VAL_BOUND; LE_EXP; ARITH_EQ] THEN ASM_ARITH_TAC);;

let CVAL_INLINE_WORD_ISHR = prove
 (`!x:N word n.
     word_ishr x n =
     LET (\v. if bit (dimindex(:N) - 1) v
              then word_add (word_shl word_UINT_MAX (dimindex(:N) - n))
                            (word_ushr v n)
              else word_ushr v n) x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  COND_CASES_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `word_or (word_shl (word_UINT_MAX:N word) (dimindex(:N) - n))
                        (word_ushr x n)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_ISHR; BIT_WORD_OR; BIT_WORD_SHL;
                  BIT_WORD_USHR; CVAL_WORD_UINT_MAX_NOT; BIT_WORD_NOT;
                  BIT_WORD_0] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
       [ASM_SIMP_TAC[ARITH_RULE `i + n < d ==> ~(d - n <= i)`];
        DISJ1_TAC THEN ASM_ARITH_TAC];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC WORD_ADD_OR THEN
      REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_AND; BIT_WORD_SHL; BIT_WORD_USHR;
                  BIT_WORD_0] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_CASES_TAC `dimindex(:N) - n <= i` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[BIT_TRIVIAL; ARITH_RULE `d - n <= i ==> d <= i + n`]];
    REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_ISHR; BIT_WORD_USHR] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[BIT_TRIVIAL; ARITH_RULE `~(i + n < d) ==> d <= i + n`]]);;

let CVAL_INLINE_WORD_ROR = prove
 (`!w:N word n.
     word_ror w n =
     LET (\v. LET (\r. word_or (word_shl v (dimindex(:N) - r)) (word_ushr v r))
                  (n MOD dimindex(:N))) w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ONCE_REWRITE_TAC[WORD_ROR_MOD] THEN
  W(fun (_,w) -> MP_TAC(ISPECL [`w:N word`; `n MOD dimindex(:N)`] WORD_ROR_SHIFTS)) THEN
  SIMP_TAC[MOD_MOD_REFL; LT_IMP_LE; MOD_LT_EQ; DIMINDEX_NONZERO] THEN
  DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[WORD_OR_SYM]);;

let CVAL_INLINE_WORD_ROL = prove
 (`!w:N word n. word_rol w n = word_ror w (dimindex(:N) - n MOD dimindex(:N))`,
  REWRITE_TAC[WORD_ROL_ROR_GEN]);;

(* ------------------------------------------------------------------------- *)
(* Comparisons (HOL4's cv_word_lo_thm .. cv_word_ge_thm): HOL4's word_lo,    *)
(* word_hi, word_hs, word_ls are HOL Light's word_ult, word_ugt, word_uge,   *)
(* word_ule; word_lt, word_gt, word_le, word_ge are word_ilt, word_igt,      *)
(* word_ile, word_ige.                                                       *)
(* ------------------------------------------------------------------------- *)

let cval_word_lt_def = new_definition
  `cval_word_lt w1 w2 msb1 msb2 =
     Cexp_if (Cexp_eq msb1 msb2)
       (Cexp_less w1 w2)
       (Cexp_if msb1 (Cexp_num 1) (Cexp_sub (Cexp_num 1) msb2))`;;

let CVAL_WORD_ILT_VAL = prove
 (`!x y:N word.
     word_ilt x y <=>
     if bit (dimindex(:N) - 1) x <=> bit (dimindex(:N) - 1) y
     then val x < val y else bit (dimindex(:N) - 1) x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_ILT; IVAL_VAL] THEN
  MP_TAC(ISPEC `x:N word` VAL_BOUND) THEN MP_TAC(ISPEC `y:N word` VAL_BOUND) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_POW] THEN
  MAP_EVERY BOOL_CASES_TAC [`bit (dimindex(:N) - 1) (x:N word)`;
                            `bit (dimindex(:N) - 1) (y:N word)`] THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN
  MP_TAC(ISPEC `x:N word` VAL_BOUND) THEN MP_TAC(ISPEC `y:N word` VAL_BOUND) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_POW] THEN INT_ARITH_TAC);;

let CVAL_REP_WORD_CMP = prove
 (`(!w1 w2:N word. cval_b2c (word_ult w1 w2) =
      Cexp_less (cval_from_word w1) (cval_from_word w2)) /\
   (!w1 w2:N word. cval_b2c (word_ugt w2 w1) =
      Cexp_less (cval_from_word w1) (cval_from_word w2)) /\
   (!w1 w2:N word. cval_b2c (word_uge w1 w2) =
      Cexp_sub (Cexp_num 1) (Cexp_less (cval_from_word w1) (cval_from_word w2))) /\
   (!w1 w2:N word. cval_b2c (word_ule w1 w2) =
      Cexp_sub (Cexp_num 1) (Cexp_less (cval_from_word w2) (cval_from_word w1)))`,
  REWRITE_TAC[cval_from_word_def; CVAL_LESS; WORD_ULT; WORD_UGT; WORD_UGE;
              WORD_ULE; GT; GE; GSYM NOT_LT; CVAL_B2C_BITVAL; cexp_sub_def;
              CVAL_INJ; bitval] THEN
  REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

let CVAL_REP_WORD_ICMP = prove
 (`(!w1 w2:N word. cval_b2c (word_ilt w1 w2) =
      cval_word_lt (cval_from_word w1) (cval_from_word w2)
        (Cexp_div (cval_from_word w1) (Cexp_num (2 EXP dimindex(:N) DIV 2)))
        (Cexp_div (cval_from_word w2) (Cexp_num (2 EXP dimindex(:N) DIV 2)))) /\
   (!w1 w2:N word. cval_b2c (word_igt w2 w1) =
      cval_word_lt (cval_from_word w1) (cval_from_word w2)
        (Cexp_div (cval_from_word w1) (Cexp_num (2 EXP dimindex(:N) DIV 2)))
        (Cexp_div (cval_from_word w2) (Cexp_num (2 EXP dimindex(:N) DIV 2)))) /\
   (!w1 w2:N word. cval_b2c (word_ile w2 w1) =
      Cexp_sub (Cexp_num 1)
        (cval_word_lt (cval_from_word w1) (cval_from_word w2)
          (Cexp_div (cval_from_word w1) (Cexp_num (2 EXP dimindex(:N) DIV 2)))
          (Cexp_div (cval_from_word w2) (Cexp_num (2 EXP dimindex(:N) DIV 2))))) /\
   (!w1 w2:N word. cval_b2c (word_ige w1 w2) =
      Cexp_sub (Cexp_num 1)
        (cval_word_lt (cval_from_word w1) (cval_from_word w2)
          (Cexp_div (cval_from_word w1) (Cexp_num (2 EXP dimindex(:N) DIV 2)))
          (Cexp_div (cval_from_word w2) (Cexp_num (2 EXP dimindex(:N) DIV 2)))))`,
  REWRITE_TAC[WORD_IGT; WORD_ILE; WORD_IGE; INT_GT; INT_GE; GSYM INT_NOT_LT;
              GSYM WORD_ILT] THEN
  REWRITE_TAC[CVAL_WORD_ILT_VAL; cval_from_word_def; cexp_div_def;
              CVAL_WORD_MSB_DIV; cval_word_lt_def; CVAL_IF; CVAL_EQ; CVAL_LESS;
              CVAL_INJ; CVAL_C2B_B2C; CVAL_C2B] THEN
  REPEAT STRIP_TAC THEN
  MAP_EVERY BOOL_CASES_TAC [`bit (dimindex(:N) - 1) (w1:N word)`;
                            `bit (dimindex(:N) - 1) (w2:N word)`] THEN
  REWRITE_TAC[BITVAL_CLAUSES; CVAL_B2C_BITVAL; ARITH_EQ; cexp_sub_def;
              CVAL_INJ; bitval] THEN
  REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Bits, subwords, joins (HOL4's cv_word_bit_thm, cv_word_bits_thm,         *)
(* cv_word_extract, cv_word_join_thm, cv_word_concat_thm). HOL Light's       *)
(* word_subword w (pos,len) : N word is HOL4's word_extract (and word_bits  *)
(* at N = M); its word_join : M word -> N word -> P word is HOL4's          *)
(* word_concat, any P, and HOL4's word_join at P = (M,N)finite_sum.          *)
(* ------------------------------------------------------------------------- *)

let CVAL_REP_WORD_BIT = prove
 (`!b w:N word. cval_b2c (bit b w) =
     Cexp_mod (Cexp_div (cval_from_word w) (cval_exp (Cexp_num 2) (Cexp_num b)))
              (Cexp_num 2)`,
  REWRITE_TAC[cval_from_word_def; cval_exp_def; cval_c2n_def; cexp_div_def;
              cexp_mod_def; CVAL_B2C_BITVAL; BIT_VAL; bitval; CVAL_INJ;
              MOD_2_CASES; GSYM NOT_ODD] THEN
  MESON_TAC[]);;

let CVAL_REP_WORD_SUBWORD = prove
 (`!(w:M word) pos len.
     cval_from_word (word_subword w (pos,len):N word) =
     Cexp_mod (Cexp_div (cval_from_word w) (cval_exp (Cexp_num 2) (Cexp_num pos)))
              (cval_exp (Cexp_num 2)
                        (cval_min (Cexp_num len) (Cexp_num (dimindex(:N)))))`,
  REWRITE_TAC[cval_from_word_def; VAL_WORD_SUBWORD; GSYM CVAL_REP_MIN_MAX;
              cval_exp_def; cval_c2n_def; cexp_div_def; cexp_mod_def]);;

let CVAL_REP_WORD_JOIN = prove
 (`!(v:M word) (w:N word).
     cval_from_word (word_join v w:P word) =
     Cexp_mod (Cexp_add (Cexp_mul (Cexp_num (2 EXP dimindex(:N)))
                                  (cval_from_word v))
                        (cval_from_word w))
              (Cexp_num (2 EXP dimindex(:P)))`,
  REWRITE_TAC[cval_from_word_def; VAL_WORD_JOIN; cexp_add_def; cexp_mul_def;
              cexp_mod_def]);;

(* ------------------------------------------------------------------------- *)
(* Bitwise and, or, xor, not (HOL4's cv_word_or_loop_def .. cv_rep_word_not).*)
(* A loop runs over its first argument's bits, smaller first; its value is   *)
(* characterised bit by bit (HOL4 does this through bitTheory's BITWISE).    *)
(* ------------------------------------------------------------------------- *)

let CVAL_WORD_LOOP_TAC =
  EXISTS_TAC `MEASURE (\p:cval#cval. cval_sum_size (FST p))` THEN
  REWRITE_TAC[WF_MEASURE; MEASURE; FORALL_PAIR_THM] THEN
  REWRITE_TAC[CVAL_TERMINATION_SIMP] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[cexp_div_def; cval_sum_size_def] THEN
  SIMP_TAC[RDIV_LT_EQ; ARITH_EQ] THEN ARITH_TAC;;

let cval_word_or_loop_def = cval_define "cval_word_or_loop"
  `cval_word_or_loop x y =
     Cexp_if (Cexp_less (Cexp_num 0) x)
       (Cexp_add (Cexp_mul (Cexp_num 2)
                    (cval_word_or_loop (Cexp_div x (Cexp_num 2))
                                       (Cexp_div y (Cexp_num 2))))
                 (cval_max (Cexp_mod x (Cexp_num 2)) (Cexp_mod y (Cexp_num 2))))
       y` (Some CVAL_WORD_LOOP_TAC);;

let cval_word_or_def = new_definition
  `cval_word_or x y =
     Cexp_if (Cexp_less x y) (cval_word_or_loop x y) (cval_word_or_loop y x)`;;

let cval_word_and_loop_def = cval_define "cval_word_and_loop"
  `cval_word_and_loop x y =
     Cexp_if (Cexp_less (Cexp_num 0) x)
       (Cexp_add (Cexp_mul (Cexp_num 2)
                    (cval_word_and_loop (Cexp_div x (Cexp_num 2))
                                        (Cexp_div y (Cexp_num 2))))
                 (Cexp_div (Cexp_add (Cexp_mod x (Cexp_num 2))
                                     (Cexp_mod y (Cexp_num 2))) (Cexp_num 2)))
       (Cexp_num 0)` (Some CVAL_WORD_LOOP_TAC);;

let cval_word_and_def = new_definition
  `cval_word_and x y =
     Cexp_if (Cexp_less x y) (cval_word_and_loop x y) (cval_word_and_loop y x)`;;

let cval_word_xor_loop_def = cval_define "cval_word_xor_loop"
  `cval_word_xor_loop x y =
     Cexp_if (Cexp_less (Cexp_num 0) x)
       (Cexp_add (Cexp_mul (Cexp_num 2)
                    (cval_word_xor_loop (Cexp_div x (Cexp_num 2))
                                        (Cexp_div y (Cexp_num 2))))
                 (Cexp_mod (Cexp_add (Cexp_mod x (Cexp_num 2))
                                     (Cexp_mod y (Cexp_num 2))) (Cexp_num 2)))
       y` (Some CVAL_WORD_LOOP_TAC);;

let cval_word_xor_def = new_definition
  `cval_word_xor x y =
     Cexp_if (Cexp_less x y) (cval_word_xor_loop x y) (cval_word_xor_loop y x)`;;

(* Bit i of 2 * k + b, b a bit, and of m through m DIV 2. *)
let CVAL_ODD_DIV_STEP = prove
 (`(!k b i. b < 2
            ==> (ODD((2 * k + b) DIV 2 EXP i) <=>
                 if i = 0 then ODD b else ODD(k DIV 2 EXP (i - 1)))) /\
   (!m i. ODD(m DIV 2 EXP i) <=>
          if i = 0 then ODD m else ODD((m DIV 2) DIV 2 EXP (i - 1)))`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN TRY DISCH_TAC THEN
  STRUCT_CASES_TAC(SPEC `i:num` num_CASES) THEN
  REWRITE_TAC[EXP; DIV_1; NOT_SUC; SUC_SUB1; GSYM DIV_DIV] THEN
  REWRITE_TAC[ODD_ADD; ODD_MULT; ARITH_ODD] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `b:num` THEN ASM_ARITH_TAC);;

let CVAL_WORD_LOOP_BITS = prove
 (`(!m n. ?k. cval_word_and_loop (Cexp_num m) (Cexp_num n) = Cexp_num k /\
              !i. ODD(k DIV 2 EXP i) <=> ODD(m DIV 2 EXP i) /\ ODD(n DIV 2 EXP i)) /\
   (!m n. ?k. cval_word_or_loop (Cexp_num m) (Cexp_num n) = Cexp_num k /\
              !i. ODD(k DIV 2 EXP i) <=> ODD(m DIV 2 EXP i) \/ ODD(n DIV 2 EXP i)) /\
   (!m n. ?k. cval_word_xor_loop (Cexp_num m) (Cexp_num n) = Cexp_num k /\
              !i. ODD(k DIV 2 EXP i) <=> ~(ODD(m DIV 2 EXP i) <=> ODD(n DIV 2 EXP i)))`,
  let tac loop_def =
    MATCH_MP_TAC num_WF THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    X_GEN_TAC `n:num` THEN ONCE_REWRITE_TAC[loop_def] THEN
    REWRITE_TAC[CVAL_IF; CVAL_LESS; CVAL_C2B_B2C; cexp_div_def; cexp_mod_def] THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `m DIV 2`) THEN
      ANTS_TAC THENL [SIMP_TAC[RDIV_LT_EQ; ARITH_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC o SPEC `n DIV 2`) THEN
      ASM_REWRITE_TAC[GSYM CVAL_REP_MIN_MAX; CVAL_IF; CVAL_LESS; CVAL_C2B_B2C;
                      cexp_add_def; cexp_mul_def; cexp_div_def; cexp_mod_def] THEN
      REWRITE_TAC[CVAL_INJ; RIGHT_EXISTS_AND_THM; UNWIND_THM1; EXISTS_REFL] THEN
      X_GEN_TAC `i:num` THEN
      CONV_TAC(RAND_CONV(ONCE_REWRITE_CONV[CONJUNCT2 CVAL_ODD_DIV_STEP])) THEN
      W(fun (_,w) -> let b = rand(lhand(rand(lhand w))) in
        MP_TAC(SPECL [`k:num`; b; `i:num`] (CONJUNCT1 CVAL_ODD_DIV_STEP))) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[MOD_2_CASES; MAX] THEN
        MAP_EVERY BOOL_CASES_TAC [`EVEN m`; `EVEN n`] THEN
        REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
        REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `i = 0` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[MOD_2_CASES; MAX; GSYM NOT_EVEN] THEN
      MAP_EVERY BOOL_CASES_TAC [`EVEN m`; `EVEN n`] THEN
      REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
      REWRITE_TAC[CVAL_INJ; RIGHT_EXISTS_AND_THM; UNWIND_THM1; EXISTS_REFL] THEN
      FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP (ARITH_RULE `~(0 < m) ==> m = 0`)) THEN
      REWRITE_TAC[DIV_0; ARITH_ODD]] in
  REPEAT CONJ_TAC THENL
   [tac cval_word_and_loop_def; tac cval_word_or_loop_def;
    tac cval_word_xor_loop_def]);;

let CVAL_REP_WORD_BITWISE = prove
 (`(!w1 w2:N word. cval_from_word (word_and w1 w2) =
      cval_word_and (cval_from_word w1) (cval_from_word w2)) /\
   (!w1 w2:N word. cval_from_word (word_or w1 w2) =
      cval_word_or (cval_from_word w1) (cval_from_word w2)) /\
   (!w1 w2:N word. cval_from_word (word_xor w1 w2) =
      cval_word_xor (cval_from_word w1) (cval_from_word w2)) /\
   (!w:N word. cval_from_word (word_not w) =
      Cexp_sub (Cexp_num (2 EXP dimindex(:N) - 1)) (cval_from_word w))`,
  let loops =
    let ths = CONJUNCTS CVAL_WORD_LOOP_BITS in
    ["cval_word_and_loop", el 0 ths; "cval_word_or_loop", el 1 ths;
     "cval_word_xor_loop", el 2 ths] in
  let LOOP_TAC (_,w) =
    let f, args = strip_comb(rand w) in
    let th = assoc (fst(dest_const f)) loops in
    X_CHOOSE_THEN `k:num` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)
      (SPECL (map rand args) th) in
  REWRITE_TAC[cval_from_word_def; cexp_sub_def; VAL_WORD_NOT] THEN
  REWRITE_TAC[cval_word_and_def; cval_word_or_def; cval_word_xor_def;
              CVAL_IF; CVAL_LESS; CVAL_C2B_B2C] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN W LOOP_TAC THEN
  REWRITE_TAC[CVAL_INJ] THEN CONV_TAC SYM_CONV THEN
  REWRITE_TAC[GSYM BITS_OF_NUM_EQ; EXTENSION; IN_BITS_OF_NUM] THEN
  ASM_REWRITE_TAC[GSYM BIT_VAL; BIT_WORD_AND_ALT; BIT_WORD_OR_ALT;
                  BIT_WORD_XOR_ALT] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The databases.                                                            *)
(* ------------------------------------------------------------------------- *)

do_list cval_code_add
  [cval_word_sub_def; cval_word_lt_def; cval_word_or_loop_def; cval_word_or_def;
   cval_word_and_loop_def; cval_word_and_def; cval_word_xor_loop_def;
   cval_word_xor_def];;

do_list (uncurry cval_rep_add)
  ["CVAL_REP_WORD_VAL", CVAL_REP_WORD_VAL;
   "CVAL_REP_WORD_WORD", CVAL_REP_WORD_WORD;
   "CVAL_REP_WORD_ZX", CVAL_REP_WORD_ZX;
   "CVAL_REP_WORD_ARITH", CVAL_REP_WORD_ARITH;
   "CVAL_REP_WORD_BIT", CVAL_REP_WORD_BIT;
   "CVAL_REP_WORD_MSB", CVAL_REP_WORD_MSB;
   "CVAL_REP_WORD_UINT_MAX", CVAL_REP_WORD_UINT_MAX;
   "CVAL_REP_WORD_SHL", CVAL_REP_WORD_SHL;
   "CVAL_REP_WORD_USHR", CVAL_REP_WORD_USHR;
   "CVAL_REP_WORD_CMP", CVAL_REP_WORD_CMP;
   "CVAL_REP_WORD_ICMP", CVAL_REP_WORD_ICMP;
   "CVAL_REP_WORD_SUBWORD", CVAL_REP_WORD_SUBWORD;
   "CVAL_REP_WORD_JOIN", CVAL_REP_WORD_JOIN;
   "CVAL_REP_WORD_BITWISE", CVAL_REP_WORD_BITWISE];;

do_list cval_inline_add
  [CVAL_INLINE_WORD_SX; CVAL_INLINE_IVAL; CVAL_INLINE_WORD_ISHR;
   CVAL_INLINE_WORD_ROL; CVAL_INLINE_WORD_ROR];;
