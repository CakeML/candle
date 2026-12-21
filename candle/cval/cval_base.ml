(* ========================================================================= *)
(* The cval translator, part 1: :cval as numbers and Booleans.               *)
(*                                                                           *)
(* cval_c2n and cval_c2b read a :cval as a number and as a Boolean (a        *)
(* positive number is true), cval_b2c encodes a Boolean, and the lemmas      *)
(* below state the Cexp_* operations of candle/compute.ml (loaded by         *)
(* candle/hol.ml) in those terms.                                            *)
(*                                                                           *)
(* Adapted from HOL4's src/num/theories/cvScript.sml (BSD licence).          *)
(* ========================================================================= *)

let CVAL_CASES = cases "cval";;
let CVAL_DISTINCT = distinctness "cval";;
let CVAL_INJ = injectivity "cval";;

let cval_c2n_def = define
  `(cval_c2n (Cexp_num n) = n) /\
   (cval_c2n (Cexp_pair p q) = 0)`;;

let cval_c2b_def = new_definition
  `cval_c2b x <=> ?k. x = Cexp_num (SUC k)`;;

let cval_b2c_def = new_definition
  `cval_b2c b = if b then Cexp_num (SUC 0) else Cexp_num 0`;;

(* ------------------------------------------------------------------------- *)
(* Syntax of :cval terms (HOL4's cvSyntax).                                  *)
(* ------------------------------------------------------------------------- *)

let cval_ty = `:cval`;;

let cval_num_tm = `Cexp_num` and cval_pair_tm = `Cexp_pair`
and cval_fst_tm = `Cexp_fst` and cval_snd_tm = `Cexp_snd`
and cval_ispair_tm = `Cexp_ispair` and cval_add_tm = `Cexp_add`
and cval_sub_tm = `Cexp_sub` and cval_mul_tm = `Cexp_mul`
and cval_div_tm = `Cexp_div` and cval_mod_tm = `Cexp_mod`
and cval_lt_tm = `Cexp_less` and cval_if_tm = `Cexp_if`
and cval_eq_tm = `Cexp_eq` and cval_c2b_tm = `cval_c2b`;;

let cval_mk1 c x = mk_comb(c, x);;
let cval_mk2 c (x, y) = list_mk_comb(c, [x; y]);;
let cval_dest1 c s tm =
  match tm with
    Comb(f, x) when f = c -> x
  | _ -> failwith s;;
let cval_dest2 c s tm =
  match tm with
    Comb(Comb(f, x), y) when f = c -> x, y
  | _ -> failwith s;;

let mk_cval_num = cval_mk1 cval_num_tm and mk_cval_fst = cval_mk1 cval_fst_tm
and mk_cval_snd = cval_mk1 cval_snd_tm and mk_cval_ispair = cval_mk1 cval_ispair_tm
and mk_cval_c2b = cval_mk1 cval_c2b_tm;;
let mk_cval_pair = cval_mk2 cval_pair_tm and mk_cval_add = cval_mk2 cval_add_tm
and mk_cval_sub = cval_mk2 cval_sub_tm and mk_cval_mul = cval_mk2 cval_mul_tm
and mk_cval_div = cval_mk2 cval_div_tm and mk_cval_mod = cval_mk2 cval_mod_tm
and mk_cval_lt = cval_mk2 cval_lt_tm and mk_cval_eq = cval_mk2 cval_eq_tm;;
let mk_cval_if (b, x, y) = list_mk_comb(cval_if_tm, [b; x; y]);;

let dest_cval_num = cval_dest1 cval_num_tm "dest_cval_num"
and dest_cval_fst = cval_dest1 cval_fst_tm "dest_cval_fst"
and dest_cval_snd = cval_dest1 cval_snd_tm "dest_cval_snd"
and dest_cval_ispair = cval_dest1 cval_ispair_tm "dest_cval_ispair"
and dest_cval_c2b = cval_dest1 cval_c2b_tm "dest_cval_c2b";;
let dest_cval_pair = cval_dest2 cval_pair_tm "dest_cval_pair"
and dest_cval_add = cval_dest2 cval_add_tm "dest_cval_add"
and dest_cval_sub = cval_dest2 cval_sub_tm "dest_cval_sub"
and dest_cval_mul = cval_dest2 cval_mul_tm "dest_cval_mul"
and dest_cval_div = cval_dest2 cval_div_tm "dest_cval_div"
and dest_cval_mod = cval_dest2 cval_mod_tm "dest_cval_mod"
and dest_cval_lt = cval_dest2 cval_lt_tm "dest_cval_lt"
and dest_cval_eq = cval_dest2 cval_eq_tm "dest_cval_eq";;
let dest_cval_if tm =
  match tm with
    Comb(Comb(Comb(f, b), x), y) when f = cval_if_tm -> b, x, y
  | _ -> failwith "dest_cval_if";;

let is_cval_num = can dest_cval_num and is_cval_fst = can dest_cval_fst
and is_cval_snd = can dest_cval_snd and is_cval_ispair = can dest_cval_ispair
and is_cval_c2b = can dest_cval_c2b and is_cval_pair = can dest_cval_pair
and is_cval_add = can dest_cval_add and is_cval_sub = can dest_cval_sub
and is_cval_mul = can dest_cval_mul and is_cval_div = can dest_cval_div
and is_cval_mod = can dest_cval_mod and is_cval_lt = can dest_cval_lt
and is_cval_eq = can dest_cval_eq and is_cval_if = can dest_cval_if;;

let CVAL_C2B = prove
 (`(!n. cval_c2b (Cexp_num n) <=> ~(n = 0)) /\
   (!p q. cval_c2b (Cexp_pair p q) <=> F)`,
  REWRITE_TAC[cval_c2b_def; CVAL_INJ; CVAL_DISTINCT] THEN
  GEN_TAC THEN STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THEN
  REWRITE_TAC[NOT_SUC; SUC_INJ; GSYM NOT_SUC] THEN MESON_TAC[]);;

let CVAL_B2C = prove
 (`(cval_b2c T = Cexp_num (SUC 0)) /\
   (cval_b2c F = Cexp_num 0) /\
   (!b. cval_c2b (cval_b2c b) <=> b) /\
   (!b. cval_b2c b = Cexp_num 1 <=> b) /\
   (!b. cval_b2c b = Cexp_num (SUC 0) <=> b) /\
   (!b. cval_b2c b = Cexp_num (if b then SUC 0 else 0))`,
  REWRITE_TAC[cval_b2c_def] THEN REPEAT CONJ_TAC THEN GEN_TAC THEN
  BOOL_CASES_TAC `b:bool` THEN
  REWRITE_TAC[CVAL_C2B; CVAL_INJ; ONE; NOT_SUC]);;

let CVAL_C2B_B2C = prove
 (`!b. cval_c2b (cval_b2c b) <=> b`,
  REWRITE_TAC[CVAL_B2C]);;

let CVAL_IF = prove
 (`!p q r. Cexp_if p q r = if cval_c2b p then q else r`,
  GEN_TAC THEN STRUCT_CASES_TAC(SPEC `p:cval` CVAL_CASES) THEN
  REWRITE_TAC[CVAL_C2B; cexp_if_def] THEN
  STRUCT_CASES_TAC(SPEC `a:num` num_CASES) THEN
  REWRITE_TAC[cexp_if_def; NOT_SUC]);;

let CVAL_IF_SAME = prove
 (`!c x. Cexp_if c x x = x`,
  REWRITE_TAC[CVAL_IF; COND_ID]);;

let CVAL_EQ = prove
 (`!p q. Cexp_eq p q = cval_b2c (p = q)`,
  REWRITE_TAC[cexp_eq_def; CVAL_B2C]);;

let CVAL_LESS = prove
 (`(!m n. Cexp_less (Cexp_num m) (Cexp_num n) = cval_b2c (m < n)) /\
   (!v x y. Cexp_less v (Cexp_pair x y) = Cexp_num 0) /\
   (!v x y. Cexp_less (Cexp_pair x y) v = Cexp_num 0)`,
  REWRITE_TAC[CVAL_B2C; cexp_less_def] THEN REPEAT CONJ_TAC THEN
  GEN_TAC THEN STRUCT_CASES_TAC(SPEC `v:cval` CVAL_CASES) THEN
  REWRITE_TAC[cexp_less_def]);;

(* The relations and operations of :num through cval_c2b and cval_c2n. *)

let CVAL_NUM_OPS = prove
 (`(!m n. m = n <=> cval_c2b (Cexp_eq (Cexp_num m) (Cexp_num n))) /\
   (!m n. m < n <=> cval_c2b (Cexp_less (Cexp_num m) (Cexp_num n))) /\
   (!m n. m > n <=> cval_c2b (Cexp_less (Cexp_num n) (Cexp_num m))) /\
   (!m n. m <= n <=> ~cval_c2b (Cexp_less (Cexp_num n) (Cexp_num m))) /\
   (!m n. m >= n <=> ~cval_c2b (Cexp_less (Cexp_num m) (Cexp_num n))) /\
   (!n. ODD n <=> cval_c2b (Cexp_mod (Cexp_num n) (Cexp_num 2))) /\
   (!n. EVEN n <=> ~cval_c2b (Cexp_mod (Cexp_num n) (Cexp_num 2))) /\
   (!m n. m + n = cval_c2n (Cexp_add (Cexp_num m) (Cexp_num n))) /\
   (!m. SUC m = cval_c2n (Cexp_add (Cexp_num m) (Cexp_num 1))) /\
   (!m n. m - n = cval_c2n (Cexp_sub (Cexp_num m) (Cexp_num n))) /\
   (!m. PRE m = cval_c2n (Cexp_sub (Cexp_num m) (Cexp_num 1))) /\
   (!m n. m * n = cval_c2n (Cexp_mul (Cexp_num m) (Cexp_num n))) /\
   (!m n. m DIV n = cval_c2n (Cexp_div (Cexp_num m) (Cexp_num n))) /\
   (!m n. m MOD n = cval_c2n (Cexp_mod (Cexp_num m) (Cexp_num n)))`,
  REWRITE_TAC[CVAL_EQ; CVAL_LESS; CVAL_B2C; cexp_add_def; cexp_sub_def;
              cexp_mul_def; cexp_div_def; cexp_mod_def; cval_c2n_def;
              CVAL_C2B; CVAL_INJ; ODD_MOD; EVEN_MOD] THEN
  ARITH_TAC);;

(* The arithmetic operations act on any arguments through cval_c2n (a pair   *)
(* counts as 0), given m DIV 0 = 0 and m MOD 0 = m.                          *)
let CVAL_OPS_C2N = prove
 (`(!v w. Cexp_add v w = Cexp_num (cval_c2n v + cval_c2n w)) /\
   (!v w. Cexp_sub v w = Cexp_num (cval_c2n v - cval_c2n w)) /\
   (!v w. Cexp_mul v w = Cexp_num (cval_c2n v * cval_c2n w)) /\
   (!v w. Cexp_div v w = Cexp_num (cval_c2n v DIV cval_c2n w)) /\
   (!v w. Cexp_mod v w = Cexp_num (cval_c2n v MOD cval_c2n w))`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `v:cval` CVAL_CASES) THEN
  STRUCT_CASES_TAC(SPEC `w:cval` CVAL_CASES) THEN
  REWRITE_TAC[cexp_add_def; cexp_sub_def; cexp_mul_def; cexp_div_def;
              cexp_mod_def; cval_c2n_def; ADD_CLAUSES; SUB_0; MULT_CLAUSES;
              DIV_ZERO; MOD_ZERO; DIV_0; MOD_0]);;

let CVAL_LESS_NUM_0 = prove
 (`!x. cval_c2b (Cexp_less (Cexp_num 0) x) <=> ?n. x = Cexp_num (SUC n)`,
  GEN_TAC THEN STRUCT_CASES_TAC(SPEC `x:cval` CVAL_CASES) THEN
  REWRITE_TAC[CVAL_LESS; CVAL_B2C; CVAL_C2B; CVAL_DISTINCT; CVAL_INJ] THEN
  MESON_TAC[num_CASES; LT_0; LT_REFL]);;

let CVAL_ISPAIR_ADD = prove
 (`!x y. Cexp_ispair (Cexp_add x y) = Cexp_num 0`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `x:cval` CVAL_CASES) THEN
  STRUCT_CASES_TAC(SPEC `y:cval` CVAL_CASES) THEN
  REWRITE_TAC[cexp_add_def; cexp_ispair_def]);;

let CVAL_C2N_ADD_MUL = prove
 (`(!v1 v2. cval_c2n (Cexp_add v1 v2) = cval_c2n v1 + cval_c2n v2) /\
   (!v1 v2. cval_c2n (Cexp_mul v1 v2) = cval_c2n v1 * cval_c2n v2)`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `v1:cval` CVAL_CASES) THEN
  STRUCT_CASES_TAC(SPEC `v2:cval` CVAL_CASES) THEN
  REWRITE_TAC[cexp_add_def; cexp_mul_def; cval_c2n_def; ADD_CLAUSES;
              MULT_CLAUSES]);;

(* Exponentiation is not a primitive: cval_exp is defined here, and its      *)
(* recursive equation (CVAL_EXP_EQ) is its compute equation.                 *)

let cval_exp_def = new_definition
  `cval_exp m n = Cexp_num (cval_c2n m EXP cval_c2n n)`;;

let CVAL_EXP_EQ = prove
 (`!b e. cval_exp b e =
         Cexp_if e
           (Cexp_if (Cexp_mod e (Cexp_num 2))
              (Cexp_mul b (cval_exp b (Cexp_sub e (Cexp_num 1))))
              (let x = cval_exp b (Cexp_div e (Cexp_num 2)) in Cexp_mul x x))
           (Cexp_num 1)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[CVAL_IF; LET_DEF; LET_END_DEF; cval_exp_def; CVAL_OPS_C2N;
              cval_c2n_def; CVAL_C2B] THEN
  STRUCT_CASES_TAC(SPEC `e:cval` CVAL_CASES) THEN
  REWRITE_TAC[cval_c2n_def; CVAL_C2B; EXP] THEN
  SPEC_TAC(`cval_c2n b`,`m:num`) THEN GEN_TAC THEN
  ASM_CASES_TAC `a = 0` THEN ASM_REWRITE_TAC[EXP] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[CVAL_INJ; GSYM EXP_ADD; GSYM(CONJUNCT2 EXP)] THEN
  AP_TERM_TAC THEN MP_TAC(SPECL [`a:num`; `2`] DIVISION) THEN
  ASM_ARITH_TAC);;

let CVAL_EXP_NUM = prove
 (`!m n. m EXP n = cval_c2n (cval_exp (Cexp_num m) (Cexp_num n))`,
  REWRITE_TAC[cval_exp_def; cval_c2n_def]);;
