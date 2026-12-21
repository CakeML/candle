(* HOL4's examples/cv_compute/examplesScript.sml: functions over :cval
   defined by hand and run with the compute primitive (HOL4's cv_compute is
   Candle's compute), and their relation to functions over :num. *)

needs "candle/cval/cval_tests/harness.ml";;
needs "candle/cval/cval_tests/hol4_harness.ml";;

(* ------------------------------------------------------------------------- *)
(* Example 1: factorial (lines 51-95).                                       *)
(* ------------------------------------------------------------------------- *)

(* Lines 58-66: the termination proof by the measure cv_size (here
   cval_sum_size). *)
let cvh_ex_factc = cval_define "cvh_ex_factc"
  `cvh_ex_factc n = Cexp_if (Cexp_less n (Cexp_num 1)) (Cexp_num 1)
                      (Cexp_mul n (cvh_ex_factc (Cexp_sub n (Cexp_num 1))))`
  (Some (cvh_wf_tac `cval_sum_size`));;

(* Lines 68-72. *)
cval_test "factc_is_fact" (fun () ->
  ignore(prove(`!n. cvh_ex_factc (Cexp_num n) = Cexp_num (FACT n)`,
    INDUCT_TAC THEN ONCE_REWRITE_TAC[cvh_ex_factc] THEN
    REWRITE_TAC[cexp_less_def; cexp_sub_def;
                ARITH_RULE `0 < 1 /\ ~(SUC n < 1) /\ SUC n - 1 = n`] THEN
    ASM_REWRITE_TAC[cexp_if_def; cexp_mul_def; FACT; CVAL_INJ])));;

(* Lines 79-85: factc 123 by the compute primitive; HOL4's EVAL of FACT 123
   is replaced by the factorial computed in OCaml. *)
let rec cvh_ml_fact n = if n < 1 then num 1 else num n */ cvh_ml_fact (n - 1);;
cval_test_eq "factc 123"
  (fun () -> compute [SPEC_ALL cvh_ex_factc] `cvh_ex_factc (Cexp_num 123)`)
  (mk_eq(`cvh_ex_factc (Cexp_num 123)`,
         mk_comb(`Cexp_num`, mk_numeral(cvh_ml_fact 123))));;

(* Lines 90-95: compute inside a tactic. Adapted: HOL4 applies cv_compute at
   every :cv subterm (TOP_DEPTH_CONV); here at the left side. *)
cval_test "fact_12 tactic" (fun () ->
  ignore(prove(`cvh_ex_factc (Cexp_num 12) = Cexp_num 479001600`,
    CONV_TAC(LAND_CONV(compute [SPEC_ALL cvh_ex_factc])) THEN REFL_TAC)));;

(* ------------------------------------------------------------------------- *)
(* Example 2: primality by trial division (lines 97-297).                    *)
(* ------------------------------------------------------------------------- *)

(* Lines 105-116: termination by the measure cv_size (n - dvs). *)
let cvh_isprimec_aux = cval_define "cvh_isprimec_aux"
  `cvh_isprimec_aux dvs n =
     Cexp_if (Cexp_less dvs n)
       (Cexp_if (Cexp_mod n dvs)
          (cvh_isprimec_aux (Cexp_add dvs (Cexp_num 2)) n)
          (Cexp_num 0))
       (Cexp_num 1)`
  (Some (cvh_wf_tac `\p:cval#cval. cval_sum_size (Cexp_sub (SND p) (FST p))`));;

(* Lines 118-127. *)
let cvh_isprimec = cval_define "cvh_isprimec"
  `cvh_isprimec n =
     Cexp_if (Cexp_less n (Cexp_num 2)) (Cexp_num 0)
       (Cexp_if (Cexp_eq n (Cexp_num 2)) (Cexp_num 1)
          (Cexp_if (Cexp_mod n (Cexp_num 2))
             (cvh_isprimec_aux (Cexp_num 3) n)
             (Cexp_num 0)))` None;;

(* Lines 129-141. *)
let cvh_primes_uptoc = cval_define "cvh_primes_uptoc"
  `cvh_primes_uptoc upto =
     Cexp_if (Cexp_ispair upto) (Cexp_num 0)
       (Cexp_if (Cexp_less (Cexp_num 1) upto)
          (Cexp_if (cvh_isprimec upto)
             (Cexp_pair upto (cvh_primes_uptoc (Cexp_sub upto (Cexp_num 1))))
             (cvh_primes_uptoc (Cexp_sub upto (Cexp_num 1))))
          (Cexp_num 0))`
  (Some (cvh_wf_tac `cval_sum_size`));;

(* Lines 147-164, 239-248: the functions over :num. *)
let cvh_isprime_aux = define
  `cvh_isprime_aux dvs n =
     if dvs < n then
       if ~(n MOD dvs = 0) then cvh_isprime_aux (dvs + 2) n else F
     else T`;;
let cvh_isprime = define
  `cvh_isprime n =
     if n < 2 then F else
     if n = 2 then T else
     if n MOD 2 = 0 then F
     else cvh_isprime_aux 3 n`;;
let cvh_primes_upto = define
  `cvh_primes_upto upto =
     if 1 < upto then
       if cvh_isprime upto then CONS upto (cvh_primes_upto (upto - 1))
       else cvh_primes_upto (upto - 1)
     else []`;;

(* Lines 166-237: isprime n <=> prime n. Excluded: a number-theoretic proof
   with no cv content; HOL Light's prime is in Library/prime.ml, which the
   cv library does not load. *)

(* Lines 250-280: the hand-written cv functions compute the functions over
   :num. Adapted: the translator proves the corresponding statements for its
   own cv functions, |- from (f x) = cval_fn_f (from x). *)
(* HOL4 proves the precondition total with isprime_aux's induction theorem;
   HOL Light's define keeps none, and the decrease (n - dvs) is not an
   argument's size, so cval_trans stops. *)
cvh_fails_with "trans isprime_aux (deficit)" "total; use cval_trans_pre"
  (fun () -> cval_trans cvh_isprime_aux);;
(* When the precondition is not proved total automatically: cval_trans_pre,
   a proof by the user (here by the measure n - dvs), registered with
   cval_pre_add (HOL4's pattern in automation/selftest.sml lines 313-319). *)
let cvh_isprime_aux_pre = ref TRUTH;;
cval_test "trans_pre isprime_aux" (fun () ->
  cvh_isprime_aux_pre := cval_trans_pre "" cvh_isprime_aux);;
cval_test "isprime_aux_pre total" (fun () ->
  let th = prove(`!dvs n. cval_pre_cvh_isprime_aux dvs n`,
    SUBGOAL_THEN `!k dvs n. n - dvs = k ==> cval_pre_cvh_isprime_aux dvs n`
      (fun th -> MESON_TAC[th]) THEN
    MATCH_MP_TAC num_WF THEN REPEAT STRIP_TAC THEN
    ONCE_REWRITE_TAC[!cvh_isprime_aux_pre] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n - (dvs + 2)`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN MATCH_MP_TAC THEN REFL_TAC]) in
  cval_pre_add (EQT_INTRO (SPEC_ALL th)));;
cval_test "trans isprime" (fun () -> ignore(cval_trans cvh_isprime));;
(* The termination of primes_upto's cv function rests on the guard
   1 < upto, which CVAL_TERMINATION_TAC does not use: the user gives the
   tactic (cval_trans_rec, HOL4's cv_trans_rec). *)
cval_test "trans_rec primes_upto" (fun () ->
  ignore(cval_trans_rec cvh_primes_upto (cvh_wf_tac `cval_sum_size`)));;

(* Lines 268-271, 286-289. *)
let cvh_ns2c = define
  `(cvh_ns2c [] = Cexp_num 0) /\
   (cvh_ns2c (CONS h t) = Cexp_pair (Cexp_num h) (cvh_ns2c t))`;;
let cvh_c2ns = define
  `(cvh_c2ns (Cexp_num 0) = []) /\
   (cvh_c2ns (Cexp_pair (Cexp_num n) c) = CONS n (cvh_c2ns c))`;;

(* Lines 291-297: the primes up to 123 by the compute primitive (then c2ns
   and REVERSE by rewriting), and by evaluating the functions over :num.
   Adapted: HOL4's EVAL of primes_upto is cval_eval, and both are checked
   against the primes computed in OCaml. *)
let cvh_primes_123 =
  let rec isp n d = d * d > n || (n mod d <> 0 && isp n (d + 1)) in
  mk_list(map mk_small_numeral (filter (fun n -> isp n 2) (2--123)), `:num`);;
cval_test_eq "primes_test1"
  (fun () ->
     (RAND_CONV(RAND_CONV(compute [SPEC_ALL cvh_primes_uptoc; SPEC_ALL cvh_isprimec;
                                   SPEC_ALL cvh_isprimec_aux])) THENC
      REWRITE_CONV[cvh_c2ns] THENC REVERSE_CONV)
     `REVERSE (cvh_c2ns (cvh_primes_uptoc (Cexp_num 123)))`)
  (mk_eq(`REVERSE (cvh_c2ns (cvh_primes_uptoc (Cexp_num 123)))`, cvh_primes_123));;
cval_test_eq "primes_test2"
  (fun () -> cval_eval `REVERSE (cvh_primes_upto 123)`)
  (mk_eq(`REVERSE (cvh_primes_upto 123)`, cvh_primes_123));;

cval_test_summary "hol4_examples";;
