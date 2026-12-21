(* ========================================================================= *)
(* The cval translator, part 4: translations of the primitives.              *)
(*                                                                           *)
(* Rep theorems for the Boolean connectives, the arithmetic and order of     *)
(* :num and :int, conditionals, let, equality, and the case constant of      *)
(* :num, added to the database under their names.                           *)
(*                                                                           *)
(* Adapted from HOL4's cv_primScript.sml                                     *)
(* (src/num/theories/cv_compute/automation, BSD licence).                    *)
(* ========================================================================= *)

needs "candle/cval/cval_rep.ml";;
needs "candle/cval/cval_define.ml";;

let CVAL_REP_BOOL = prove
 (`(cval_b2c T = Cexp_num 1) /\
   (cval_b2c F = Cexp_num 0) /\
   (!b. cval_b2c (~b) = Cexp_sub (Cexp_num 1) (cval_b2c b)) /\
   (!b1 b2. cval_b2c (b1 /\ b2) =
            Cexp_if (cval_b2c b1) (cval_b2c b2) (Cexp_num 0)) /\
   (!b1 b2. cval_b2c (b1 \/ b2) =
            Cexp_if (cval_b2c b1) (Cexp_num 1) (cval_b2c b2)) /\
   (!b1 b2. cval_b2c (b1 ==> b2) =
            Cexp_if (cval_b2c b1) (cval_b2c b2) (Cexp_num 1))`,
  REWRITE_TAC[CVAL_IF] THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  W(fun (_,w) -> MAP_EVERY BOOL_CASES_TAC
                   (filter (fun v -> type_of v = bool_ty) (frees w))) THEN
  REWRITE_TAC[CVAL_B2C; CVAL_C2B; cexp_sub_def; ONE] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let CVAL_REP_NUM = prove
 (`(!n. Cexp_num (SUC n) = Cexp_add (Cexp_num n) (Cexp_num 1)) /\
   (!n. Cexp_num (PRE n) = Cexp_sub (Cexp_num n) (Cexp_num 1)) /\
   (!m n. Cexp_num (m + n) = Cexp_add (Cexp_num m) (Cexp_num n)) /\
   (!m n. Cexp_num (m - n) = Cexp_sub (Cexp_num m) (Cexp_num n)) /\
   (!m n. Cexp_num (m * n) = Cexp_mul (Cexp_num m) (Cexp_num n)) /\
   (!m n. Cexp_num (m DIV n) = Cexp_div (Cexp_num m) (Cexp_num n)) /\
   (!m n. Cexp_num (m MOD n) = Cexp_mod (Cexp_num m) (Cexp_num n)) /\
   (!m n. Cexp_num (m EXP n) = cval_exp (Cexp_num m) (Cexp_num n))`,
  REWRITE_TAC[cexp_add_def; cexp_sub_def; cexp_mul_def; cexp_div_def;
              cexp_mod_def; cval_exp_def; cval_c2n_def; ADD1; CVAL_INJ] THEN
  ARITH_TAC);;

let CVAL_REP_NUM_REL = prove
 (`(!n. cval_b2c (ODD n) = Cexp_mod (Cexp_num n) (Cexp_num 2)) /\
   (!n. cval_b2c (EVEN n) =
        Cexp_sub (Cexp_num 1) (Cexp_mod (Cexp_num n) (Cexp_num 2))) /\
   (!m n. cval_b2c (m < n) = Cexp_less (Cexp_num m) (Cexp_num n)) /\
   (!m n. cval_b2c (m <= n) =
          Cexp_sub (Cexp_num 1) (Cexp_less (Cexp_num n) (Cexp_num m))) /\
   (!m n. cval_b2c (m > n) = Cexp_less (Cexp_num n) (Cexp_num m)) /\
   (!m n. cval_b2c (m >= n) =
          Cexp_sub (Cexp_num 1) (Cexp_less (Cexp_num m) (Cexp_num n)))`,
  REWRITE_TAC[CVAL_LESS; cexp_mod_def; cexp_sub_def; CVAL_B2C; GT; GE] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[CVAL_INJ; GSYM NOT_LT; GSYM NOT_ODD; ODD_MOD] THEN
  TRY(MP_TAC(SPECL [`n:num`; `2`] MOD_LT_EQ) THEN
      REWRITE_TAC[ARITH_EQ] THEN
      SPEC_TAC(`n MOD 2`,`k:num`) THEN GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `k = 0 \/ k = 1` STRIP_ASSUME_TAC THENL
       [ASM_ARITH_TAC; ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV]) THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

(* min, max. *)

let cval_min_def = new_definition
  `cval_min x y = Cexp_if (Cexp_less x y) x y`;;

let cval_max_def = new_definition
  `cval_max x y = Cexp_if (Cexp_less x y) y x`;;

let CVAL_REP_MIN_MAX = prove
 (`(!m n. Cexp_num (MIN m n) = cval_min (Cexp_num m) (Cexp_num n)) /\
   (!m n. Cexp_num (MAX m n) = cval_max (Cexp_num m) (Cexp_num n))`,
  REWRITE_TAC[cval_min_def; cval_max_def; CVAL_IF; CVAL_LESS; CVAL_B2C;
              CVAL_C2B; CVAL_COND_SUC0; MIN; MAX] THEN
  REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN
  REWRITE_TAC[CVAL_INJ] THEN ASM_ARITH_TAC);;

(* gcd by Euclid's algorithm; HOL Light's gcd on num is tupled. *)
let cval_gcd_def =
  let mod_facts (asl,w) =
    let ms = find_terms (fun t -> try fst(dest_const(rator(rator t))) = "MOD"
                                  with Failure _ -> false) w in
    MAP_EVERY (fun t -> let m = rand(rator t) and n = rand t in
                        MP_TAC(SPECL [m; n] MOD_LT_EQ) THEN
                        MP_TAC(SPECL [m; n] MOD_LE)) ms (asl,w) in
  cval_define "cval_gcd"
   `cval_gcd a b = Cexp_if a (cval_gcd (Cexp_mod b a) a) b`
   (Some
     (EXISTS_TAC `MEASURE (\p:cval#cval.
                    cval_c2n (FST p) + cval_c2n (SND p) +
                    (cval_c2n (FST p) - cval_c2n (SND p)))` THEN
      REWRITE_TAC[WF_MEASURE; MEASURE] THEN REPEAT GEN_TAC THEN
      DISJ_CASES_THEN (REPEAT_TCL CHOOSE_THEN SUBST1_TAC)
        (SPEC `a:cval` CVAL_CASES) THEN
      REWRITE_TAC[CVAL_C2B] THEN DISCH_TAC THEN
      DISJ_CASES_THEN (REPEAT_TCL CHOOSE_THEN SUBST1_TAC)
        (SPEC `b:cval` CVAL_CASES) THEN
      REWRITE_TAC[cexp_mod_def; cval_c2n_def] THEN
      mod_facts THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC));;

let CVAL_REP_GCD = prove
 (`!a b. Cexp_num (gcd(a,b)) = cval_gcd (Cexp_num a) (Cexp_num b)`,
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN
  X_GEN_TAC `b:num` THEN
  GEN_REWRITE_TAC RAND_CONV [cval_gcd_def] THEN
  REWRITE_TAC[CVAL_IF; CVAL_C2B; cexp_mod_def] THEN
  ASM_CASES_TAC `a = 0` THEN ASM_REWRITE_TAC[] THENL
   [AP_TERM_TAC THEN NUMBER_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `b MOD a`) THEN
    ASM_REWRITE_TAC[MOD_LT_EQ] THEN
    DISCH_THEN(SUBST1_TAC o SYM o SPEC `a:num`) THEN
    AP_TERM_TAC THEN
    MP_TAC(SPECL [`a:num`; `b DIV a`; `b MOD a`]
             (NUMBER_RULE `!a q r. gcd(a,q * a + r) = gcd(r,a)`)) THEN
    MP_TAC(SPECL [`b:num`; `a:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT1 th)])]);;

(* ------------------------------------------------------------------------- *)
(* :int, encoded as in candle/cval/cval_type.ml. Division and remainder are  *)
(* HOL Light's div and rem: Euclidean (0 <= m rem n < abs n), m div 0 = 0    *)
(* and m rem 0 = m.                                                          *)
(* ------------------------------------------------------------------------- *)

let cval_abs_def = new_definition
  `cval_abs i = Cexp_if (Cexp_ispair i) (Cexp_fst i) i`;;

let cval_int_neg_def = new_definition
  `cval_int_neg x =
     Cexp_if (Cexp_eq x (Cexp_num 0)) x
       (Cexp_if (Cexp_ispair x) (Cexp_fst x) (Cexp_pair x (Cexp_num 0)))`;;

let cval_int_lt_def = new_definition
  `cval_int_lt i j =
     Cexp_if (Cexp_ispair i)
       (Cexp_if (Cexp_ispair j) (Cexp_less (cval_abs j) (cval_abs i))
                (Cexp_num 1))
       (Cexp_if (Cexp_ispair j) (Cexp_num 0) (Cexp_less i j))`;;

let cval_int_add_def = new_definition
  `cval_int_add i j =
     Cexp_if (Cexp_ispair i)
       (Cexp_if (Cexp_ispair j)
          (Cexp_pair (Cexp_add (Cexp_fst i) (Cexp_fst j)) (Cexp_num 0))
          (Cexp_if (cval_int_lt j (Cexp_fst i))
             (Cexp_pair (Cexp_sub (Cexp_fst i) j) (Cexp_num 0))
             (Cexp_sub j (Cexp_fst i))))
       (Cexp_if (Cexp_ispair j)
          (Cexp_if (cval_int_lt i (Cexp_fst j))
             (Cexp_pair (Cexp_sub (Cexp_fst j) i) (Cexp_num 0))
             (Cexp_sub i (Cexp_fst j)))
          (Cexp_add i j))`;;

let cval_int_mul_def = new_definition
  `cval_int_mul i j =
     Cexp_if (Cexp_eq i (Cexp_num 0)) (Cexp_num 0)
     (Cexp_if (Cexp_eq j (Cexp_num 0)) (Cexp_num 0)
     (Cexp_if (Cexp_ispair i)
        (Cexp_if (Cexp_ispair j) (Cexp_mul (Cexp_fst i) (Cexp_fst j))
           (Cexp_pair (Cexp_mul (Cexp_fst i) j) (Cexp_num 0)))
        (Cexp_if (Cexp_ispair j)
           (Cexp_pair (Cexp_mul i (Cexp_fst j)) (Cexp_num 0))
           (Cexp_mul i j))))`;;

(* The quotient of a negative i by j rounded away from zero. *)
let cval_int_divup_def = new_definition
  `cval_int_divup i j =
     Cexp_if (Cexp_mod (Cexp_fst i) (cval_abs j))
       (Cexp_add (Cexp_div (Cexp_fst i) (cval_abs j)) (Cexp_num 1))
       (Cexp_div (Cexp_fst i) (cval_abs j))`;;

let cval_int_div_def = new_definition
  `cval_int_div i j =
     Cexp_if (Cexp_eq j (Cexp_num 0)) (Cexp_num 0)
       (Cexp_if (Cexp_ispair i)
          (Cexp_if (Cexp_ispair j) (cval_int_divup i j)
             (cval_int_neg (cval_int_divup i j)))
          (Cexp_if (Cexp_ispair j) (cval_int_neg (Cexp_div i (Cexp_fst j)))
             (Cexp_div i j)))`;;

let cval_int_rem_def = new_definition
  `cval_int_rem i j =
     Cexp_if (Cexp_eq j (Cexp_num 0)) i
       (Cexp_if (Cexp_ispair i)
          (Cexp_if (Cexp_mod (Cexp_fst i) (cval_abs j))
             (Cexp_sub (cval_abs j) (Cexp_mod (Cexp_fst i) (cval_abs j)))
             (Cexp_num 0))
          (Cexp_mod i (cval_abs j)))`;;

let CVAL_FROM_INT_NUM = prove
 (`!n. cval_from_int (&n) = Cexp_num n`,
  REWRITE_TAC[cval_from_int_def; INT_OF_NUM_LT; LT; NUM_OF_INT_OF_NUM]);;

let CVAL_FROM_INT_NEG = prove
 (`!n. cval_from_int (--(&n)) =
       if n = 0 then Cexp_num 0 else Cexp_pair (Cexp_num n) (Cexp_num 0)`,
  GEN_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[INT_NEG_0; CVAL_FROM_INT_NUM] THEN
  REWRITE_TAC[cval_from_int_def; INT_NEG_NEG; NUM_OF_INT_OF_NUM] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN
  ASM_REWRITE_TAC[INT_NEG_LT0; INT_OF_NUM_LT; LT_NZ]);;

let CVAL_INT_NUM_CASES = prove
 (`(!m n. &m + --(&n):int = if n <= m then &(m - n) else --(&(n - m))) /\
   (!m n. --(&m) + &n:int = if m <= n then &(n - m) else --(&(m - n))) /\
   (!m n. --(&m) + --(&n):int = --(&(m + n))) /\
   (!m n. &m < --(&n):int <=> F) /\
   (!m n. --(&m) < &n:int <=> ~(m = 0 /\ n = 0)) /\
   (!m n. --(&m) < --(&n):int <=> n < m) /\
   (!x y:int. x - y = x + --y) /\
   (!m n. --(&m) = &n:int <=> m = 0 /\ n = 0)`,
  REWRITE_TAC[GSYM INT_OF_NUM_SUB_CASES; GSYM INT_OF_NUM_ADD] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_EQ] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  MP_TAC(SPEC `m:num` INT_POS) THEN MP_TAC(SPEC `n:num` INT_POS) THEN
  INT_ARITH_TAC);;

(* Splits each integer variable into &n or --(&n), evaluates the integer     *)
(* side to such a form and the cval side, then case splits.                  *)
let CVAL_INT_TAC =
  let int_cases v =
    let n = mk_var("n_" ^ fst(dest_var v), `:num`) in
    DISJ_CASES_THEN (X_CHOOSE_THEN n SUBST_ALL_TAC) (SPEC v INT_IMAGE) in
  let ths =
    [CVAL_FROM_INT_NUM; CVAL_FROM_INT_NEG; CVAL_INT_NUM_CASES; INT_NEG_NEG;
     INT_NEG_0; INT_NEG_ADD; INT_MUL_LNEG; INT_MUL_RNEG; INT_OF_NUM_ADD;
     INT_OF_NUM_MUL; INT_OF_NUM_LT; INT_OF_NUM_EQ; INT_OF_NUM_DIV;
     INT_OF_NUM_REM; INT_DIV_RNEG; INT_REM_RNEG; INT_DIV_LNEG; INT_REM_LNEG;
     INT_ABS_NUM; INT_ABS_NEG; INT_SGN; INT_ADD_LID; INT_ADD_RID;
     INT_LT_REFL; MULT_EQ_0; ADD_EQ_0; DIV_0; MOD_0;
     cval_abs_def; cval_int_neg_def; cval_int_lt_def; cval_int_add_def;
     cval_int_mul_def; cval_int_divup_def; cval_int_div_def; cval_int_rem_def;
     cexp_ispair_def; cexp_fst_def; cexp_add_def; cexp_sub_def; cexp_mul_def;
     cexp_div_def; cexp_mod_def; CVAL_IF; CVAL_LESS; CVAL_EQ; CVAL_B2C;
     CVAL_C2B; CVAL_C2B_B2C; CVAL_INJ; CVAL_DISTINCT; NOT_SUC] in
  let cond_of t = rand(rator(rator t)) in
  let innermost t = is_cond t && not(can (find_term is_cond) (cond_of t)) in
  let rec split (asl, w) =
    match (try Some(find_term innermost w) with Failure _ -> None) with
      None -> ALL_TAC (asl, w)
    | Some t -> (ASM_CASES_TAC (cond_of t) THEN ASM_REWRITE_TAC ths THEN
                 split) (asl, w) in
  let mod_facts (asl, w) =
    let is_mod t = match t with
        Comb(Comb(Const("MOD",_),_),_) -> true | _ -> false in
    let ms = find_terms is_mod (list_mk_conj(w :: map (concl o snd) asl)) in
    MAP_EVERY (fun t -> ASSUME_TAC(SPECL [rand(rator t); rand t] MOD_LT_EQ))
              ms (asl, w) in
  W(fun (_,w) -> MAP_EVERY int_cases
                   (filter (fun v -> type_of v = `:int`) (frees w))) THEN
  let subst_var th =
    let c = concl th in
    if is_eq c && is_var(lhs c) && not(free_in (lhs c) (rhs c))
    then SUBST_ALL_TAC th else failwith "subst_var" in
  REWRITE_TAC ths THEN split THEN
  REPEAT(FIRST_X_ASSUM subst_var) THEN
  RULE_ASSUM_TAC(REWRITE_RULE(DE_MORGAN_THM :: NOT_LE :: NOT_LT :: ths)) THEN
  mod_facts THEN ASM_ARITH_TAC;;

let CVAL_REP_INT = prove
 (`(!n. cval_from_int (&n) = Cexp_num n) /\
   (!i. cval_from_int (--i) = cval_int_neg (cval_from_int i)) /\
   (!i. cval_from_int (abs i) = cval_abs (cval_from_int i)) /\
   (!i j. cval_from_int (i + j) =
          cval_int_add (cval_from_int i) (cval_from_int j)) /\
   (!i j. cval_from_int (i - j) =
          cval_int_add (cval_from_int i) (cval_int_neg (cval_from_int j))) /\
   (!i j. cval_from_int (i * j) =
          cval_int_mul (cval_from_int i) (cval_from_int j)) /\
   (!i j. cval_from_int (i div j) =
          cval_int_div (cval_from_int i) (cval_from_int j)) /\
   (!i j. cval_from_int (i rem j) =
          cval_int_rem (cval_from_int i) (cval_from_int j))`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN CVAL_INT_TAC);;

let CVAL_REP_INT_LT = prove
 (`!i j. cval_b2c (i < j) = cval_int_lt (cval_from_int i) (cval_from_int j)`,
  REPEAT GEN_TAC THEN CVAL_INT_TAC);;

let CVAL_REP_INT_NUM_OF_INT = prove
 (`!i. &0 <= i ==> Cexp_num (num_of_int i) = cval_from_int i`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[cval_from_int_def] THEN ASM_REWRITE_TAC[GSYM INT_NOT_LE]);;

let CVAL_REP_INT_REL = prove
 (`(!i j. cval_b2c (i <= j) =
          Cexp_if (cval_int_lt (cval_from_int j) (cval_from_int i))
                  (Cexp_num 0) (Cexp_num 1)) /\
   (!i j. cval_b2c (i > j) = cval_int_lt (cval_from_int j) (cval_from_int i)) /\
   (!i j. cval_b2c (i >= j) =
          Cexp_if (cval_int_lt (cval_from_int i) (cval_from_int j))
                  (Cexp_num 0) (Cexp_num 1))`,
  REWRITE_TAC[GSYM INT_NOT_LT; INT_GT; INT_GE; GSYM CVAL_REP_INT_LT; CVAL_IF] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  W(fun (_,w) -> MAP_EVERY BOOL_CASES_TAC
    (setify(find_terms (fun t -> is_comb t && is_comb(rator t) &&
                                 rator(rator t) = `(<):int->int->bool`) w))) THEN
  REWRITE_TAC[CVAL_B2C; CVAL_C2B] THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Conditionals, let, equality, the arbitrary value.                         *)
(* ------------------------------------------------------------------------- *)

let CVAL_REP_IF = prove
 (`!p1 c1 b p2 c2 (f:A->cval) t p3 c3 e.
     cval_rep p1 c1 cval_b2c b /\ cval_rep p2 c2 f t /\ cval_rep p3 c3 f e
     ==> cval_rep (p1 /\ (b ==> p2) /\ (~b ==> p3))
                  (Cexp_if c1 c2 c3) f (if b then t else e)`,
  REWRITE_TAC[cval_rep_def; CVAL_IF] THEN REPEAT GEN_TAC THEN
  BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[CVAL_B2C]);;

let CVAL_REP_LET = prove
 (`!p1 c1 (a:A->cval) x p2 c2 (b:B->cval) y.
     cval_rep p1 c1 a x /\ (!v. cval_rep (p2 v) (c2 (a v)) b (y v))
     ==> cval_rep (p1 /\ !v. v = x ==> p2 v) (LET c2 c1) b (LET y x)`,
  REWRITE_TAC[cval_rep_def; LET_DEF; LET_END_DEF] THEN MESON_TAC[]);;

let CVAL_REP_EQ = prove
 (`!p1 c1 (f:A->cval) x p2 c2 y t.
     cval_rep p1 c1 f x /\ cval_rep p2 c2 f y /\ cval_from_to f t
     ==> cval_rep (p1 /\ p2) (Cexp_eq c1 c2) cval_b2c (x = y)`,
  REWRITE_TAC[cval_rep_def; cval_from_to_def; CVAL_EQ] THEN
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN ASM_MESON_TAC[]);;

(* The value of a function outside its clauses (candle/cval/cval_trans.ml)  *)
(* and of a match that falls through: translatable only under precondition  *)
(* F.                                                                        *)
let cval_unspec_def = new_definition
  `cval_unspec (y:A) = y`;;

let CVAL_REP_UNSPEC = prove
 (`!(f:A->cval) y. cval_rep F (Cexp_num 0) f (cval_unspec y)`,
  REWRITE_TAC[cval_rep_def]);;

(* HOL4's cv_rep_arb, for ARB and for @x. F, the value HOL Light's match    *)
(* takes when no clause applies.                                             *)
let CVAL_REP_ARB = prove
 (`(!f:A->cval. cval_rep F (Cexp_num 0) f ARB) /\
   (!f:A->cval. cval_rep F (Cexp_num 0) f (@x. F))`,
  REWRITE_TAC[cval_rep_def]);;

(* ------------------------------------------------------------------------- *)
(* The case constant of :num.                                                *)
(* ------------------------------------------------------------------------- *)

let cval_case_num_def = define
  `(cval_case_num (a:A) f 0 = a) /\
   (cval_case_num a f (SUC n) = f n)`;;

let CVAL_REP_CASE_NUM = prove
 (`!p1 c1 x p2 c2 (g:A->cval) y p3 c3 z.
     cval_rep p1 c1 Cexp_num x /\
     cval_rep p2 c2 g y /\
     (!v. cval_rep (p3 v) (c3 (Cexp_num v)) g (z v))
     ==> cval_rep (p1 /\ (x = 0 ==> p2) /\ (!n. x = SUC n ==> p3 n))
           (Cexp_if (Cexp_less (Cexp_num 0) c1)
              (LET (\v. c3 v) (Cexp_sub c1 (Cexp_num 1))) c2)
           g (cval_case_num y z x)`,
  REWRITE_TAC[cval_rep_def; CVAL_IF; LET_DEF; LET_END_DEF] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(SPEC `x:num` num_CASES) THEN
  REWRITE_TAC[cval_case_num_def; NOT_SUC; SUC_INJ] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o C MP (ASSUME `p1:bool`)) THEN
  REWRITE_TAC[CVAL_LESS; CVAL_C2B_B2C; cexp_sub_def; LT_0;
              LT_REFL; SUC_SUB1] THEN
  ASM_MESON_TAC[]);;

do_list (uncurry cval_rep_add)
  ["CVAL_REP_BOOL", CVAL_REP_BOOL;
   "CVAL_REP_NUM", CVAL_REP_NUM;
   "CVAL_REP_NUM_REL", CVAL_REP_NUM_REL;
   "CVAL_REP_MIN_MAX", CVAL_REP_MIN_MAX;
   "CVAL_REP_GCD", CVAL_REP_GCD;
   "CVAL_REP_INT", CVAL_REP_INT;
   "CVAL_REP_INT_LT", CVAL_REP_INT_LT;
   "CVAL_REP_INT_REL", CVAL_REP_INT_REL;
   "CVAL_REP_INT_NUM_OF_INT", CVAL_REP_INT_NUM_OF_INT;
   "CVAL_REP_IF", CVAL_REP_IF;
   "CVAL_REP_LET", CVAL_REP_LET;
   "CVAL_REP_EQ", CVAL_REP_EQ;
   "CVAL_REP_UNSPEC", CVAL_REP_UNSPEC;
   "CVAL_REP_ARB", CVAL_REP_ARB;
   "CVAL_REP_CASE_NUM", CVAL_REP_CASE_NUM];;
