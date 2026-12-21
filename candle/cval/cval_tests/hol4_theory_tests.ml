(* HOL4's src/num/theories/cv_compute/automation/theory_tests/: translations
   that reach a theory through several parent theories.

   HOL Light has no theories: the translation databases are session values.
   Two translations of one thing therefore never
   meet when theories are merged; the second is rejected when it is added,
   as HOL4 rejects it within one theory (automation/selftest.sml line 470).
   A second translation that HOL4 makes in another theory, where its cv
   function's name is free, is made here under another name. *)

needs "candle/cval/cval_tests/harness.ml";;
needs "candle/cval/cval_tests/hol4_harness.ml";;

(* ------------------------------------------------------------------------- *)
(* someplaceguyScript.sml: cv_eval agrees with EVAL. HOL Light's evaluation *)
(* is rewriting with the definition and NUM_REDUCE_CONV.                     *)
(* ------------------------------------------------------------------------- *)

let cvh_square = define `cvh_square n = n * n`;;
cval_test "trans square" (fun () -> ignore(cval_trans cvh_square));;
cval_test "square 1234567 as EVAL" (fun () ->
  let th = cval_eval `cvh_square 1234567` in
  let r = (REWRITE_CONV[cvh_square] THENC NUM_REDUCE_CONV) `cvh_square 1234567` in
  if hyp th <> [] || not (aconv (concl th) (concl r))
  then failwith (string_of_thm th ^ " against " ^ string_of_thm r));;

(* ------------------------------------------------------------------------- *)
(* cvrepbase, cvrepleft, cvrepright, cvrepdiamond: sq's translation reaches *)
(* cvrepdiamond through both parents, which is not a conflict: here the same *)
(* theorem is added a second time.                                           *)
(* ------------------------------------------------------------------------- *)

let cvh_sq = define `cvh_sq n = n * n`;;
let cvh_sq_thm = ref TRUTH;;
cval_test "trans sq" (fun () -> cvh_sq_thm := cval_trans cvh_sq);;
let cvh_dbl = define `cvh_dbl n = n + n`;;
let cvh_inc1 = define `cvh_inc1 n = n + 1`;;
let cvh_tpl = define `cvh_tpl n = 3 * n`;;

let cvh_left_sq = define `cvh_left_sq n = cvh_sq n + 1`;;
cval_test "trans left_sq" (fun () -> ignore(cval_trans cvh_left_sq));;
let cvh_right_sq = define `cvh_right_sq n = cvh_sq n + 1`;;
cval_test "trans right_sq" (fun () -> ignore(cval_trans cvh_right_sq));;

cval_test "diamond: sq added again" (fun () ->
  cval_rep_add "cvh_sq_via_right" !cvh_sq_thm);;
let cvh_both_sq = define `cvh_both_sq n = cvh_left_sq n + cvh_right_sq n + cvh_sq n`;;
cval_test "trans both_sq" (fun () -> ignore(cval_trans cvh_both_sq));;
cval_test_eq "eval both_sq" (fun () -> cval_eval `cvh_both_sq 3`)
  `cvh_both_sq 3 = 29`;;

(* ------------------------------------------------------------------------- *)
(* cvrepclash1, cvrepclash2, cvrepclashuse: one theorem translating dbl and *)
(* inc1, another translating dbl differently and tpl.                        *)
(* ------------------------------------------------------------------------- *)

(* cvrepclash1. *)
let cvh_dbl_thm = ref TRUTH and cvh_inc1_thm = ref TRUTH;;
cval_test "trans dbl" (fun () -> cvh_dbl_thm := cval_trans cvh_dbl);;
cval_test "trans inc1" (fun () -> cvh_inc1_thm := cval_trans cvh_inc1);;
cval_test "delete dbl, inc1" (fun () ->
  cval_rep_delete "cval_fn_cvh_dbl"; cval_rep_delete "cval_fn_cvh_inc1");;
cval_test "add dbl_inc1" (fun () ->
  cval_rep_add "cvh_dbl_inc1" (CONJ !cvh_dbl_thm !cvh_inc1_thm));;

(* cvrepclash2: dbl by dbl n = 2 * n, its cv function named cvh_cv_dbl2. *)
let cvh_cv_dbl2 = cval_define "cvh_cv_dbl2"
  `cvh_cv_dbl2 n = Cexp_mul (Cexp_num 2) n` None;;
cval_code_add cvh_cv_dbl2;;
let cvh_dbl2_thm = prove
 (`!n. Cexp_num (cvh_dbl n) = cvh_cv_dbl2 (Cexp_num n)`,
  REWRITE_TAC[cvh_cv_dbl2; cexp_mul_def; cvh_dbl; CVAL_INJ] THEN ARITH_TAC);;
let cvh_tpl_thm = ref TRUTH;;
cval_test "trans tpl" (fun () -> cvh_tpl_thm := cval_trans cvh_tpl);;
cval_test "delete tpl" (fun () -> cval_rep_delete "cval_fn_cvh_tpl");;

(* cvrepclashuse: HOL4 loads both and reports the ambiguity when quad needs
   dbl; here the clashing theorem is rejected when added, naming the entry
   to delete. *)
let cvh_quad = define `cvh_quad n = cvh_dbl (cvh_dbl n)`;;
cvh_fails_with "add clashing dbl_tpl" "cval_rep_delete \"cvh_dbl_inc1\""
  (fun () -> cval_rep_add "cvh_dbl_tpl" (CONJ cvh_dbl2_thm !cvh_tpl_thm));;

(* The other part of the first clashing theorem still works; tpl, whose
   translation was in the rejected theorem, is added alone. *)
cval_test_eq "eval inc1" (fun () -> cval_eval `cvh_inc1 2`) `cvh_inc1 2 = 3`;;
cval_test "add tpl" (fun () -> cval_rep_add "cvh_tpl_only" !cvh_tpl_thm);;
cval_test_eq "eval tpl" (fun () -> cval_eval `cvh_tpl 2`) `cvh_tpl 2 = 6`;;

cval_test "trans quad" (fun () -> ignore(cval_trans cvh_quad));;
cval_test_eq "eval quad" (fun () -> cval_eval `cvh_quad 3`) `cvh_quad 3 = 12`;;

(* ------------------------------------------------------------------------- *)
(* cvftbase, cvftleft, cvftright, cvftuse: two from/to encodings of colour. *)
(* The second, which HOL4 defines in another theory under the same names, is *)
(* here a copy of the first under other names.                               *)
(* ------------------------------------------------------------------------- *)

let cvh_colour_INDUCT, cvh_colour_RECURSION = define_type
  "cvh_colour = Cvh_colRed | Cvh_colGreen num";;
let cvh_shade = define
  `cvh_shade c = match c with Cvh_colRed -> 0 | Cvh_colGreen n -> n + 1`;;

(* cvftleft. *)
cval_test "define_from_to colour" (fun () -> cval_define_from_to `:cvh_colour`);;

(* cvftright. *)
let cvh_from_colour2 = new_definition
  (mk_eq(mk_comb(mk_var("cvh_from_colour2", `:cvh_colour->cval`), `c:cvh_colour`),
         mk_comb(cval_from_for `:cvh_colour`, `c:cvh_colour`)));;
let cvh_to_colour2 = new_definition
  (mk_eq(mk_comb(mk_var("cvh_to_colour2", `:cval->cvh_colour`), `v:cval`),
         mk_comb(cval_to_for `:cvh_colour`, `v:cval`)));;
let cvh_colour2_from_to = prove
 (`cval_from_to cvh_from_colour2 cvh_to_colour2`,
  MP_TAC(cval_from_to_for `:cvh_colour`) THEN
  REWRITE_TAC[cval_from_to_def; cvh_from_colour2; cvh_to_colour2]);;

(* cvftuse: HOL4 reports the clash, naming cv_from_to_delete, when shade
   needs colour; here when the second encoding is added. *)
cvh_fails_with "add second colour encoding" "cval_from_to_delete"
  (fun () -> cval_from_to_add "cvh_colour_right" cvh_colour2_from_to);;
cval_test "trans shade" (fun () -> ignore(cval_trans cvh_shade));;
cval_test_eq "eval shade" (fun () -> cval_eval `cvh_shade (Cvh_colGreen 2)`)
  `cvh_shade (Cvh_colGreen 2) = 3`;;

(* ------------------------------------------------------------------------- *)
(* cvwordbytesScript.sml: word_of_bytes, word_to_bytes. Excluded: HOL      *)
(* Light's words have neither (HOL4's byteTheory).                           *)
(* ------------------------------------------------------------------------- *)

cval_test_summary "hol4_theory_tests";;
