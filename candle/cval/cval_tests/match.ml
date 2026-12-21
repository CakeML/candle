(* Tests of match, function, paired abstractions and let in right-hand
   sides. *)

needs "candle/cval/cval_tests/harness.ml";;

let cvt_m1 = define
  `cvt_m1 (l:num list) = match l with [] -> 0 | CONS h t -> h + LENGTH t`;;
cval_test "trans m1" (fun () -> ignore(cval_trans cvt_m1));;
cval_test_eq "eval m1" (fun () -> cval_eval `cvt_m1 [3;4;5]`) `cvt_m1 [3;4;5] = 5`;;

(* Numeral patterns. *)
let cvt_m2 = define
  `cvt_m2 n = match n with 0 -> 10 | 1 -> 20 | SUC m -> m`;;
cval_test "trans m2" (fun () -> ignore(cval_trans cvt_m2));;
cval_test_eq "eval m2" (fun () -> cval_eval `cvt_m2 1`) `cvt_m2 1 = 20`;;
cval_test_eq "eval m2b" (fun () -> cval_eval `cvt_m2 7`) `cvt_m2 7 = 6`;;

(* Guards, overlapping rows (first match). *)
let cvt_m3 = define
  `cvt_m3 (l:num list) = match l with CONS h t when h > 2 -> h | _ -> 0`;;
cval_test "trans m3" (fun () -> ignore(cval_trans cvt_m3));;
cval_test_eq "eval m3" (fun () -> cval_eval `cvt_m3 [3]`) `cvt_m3 [3] = 3`;;
cval_test_eq "eval m3b" (fun () -> cval_eval `cvt_m3 [1]`) `cvt_m3 [1] = 0`;;

let cvt_m4 = define
  `cvt_m4 (l:num list) =
     match l with CONS h (CONS h' t) when h < h' -> h' | CONS h t -> h | [] -> 0`;;
cval_test "trans m4" (fun () -> ignore(cval_trans cvt_m4));;
cval_test_eq "eval m4" (fun () -> cval_eval `cvt_m4 [1;5]`) `cvt_m4 [1;5] = 5`;;
cval_test_eq "eval m4b" (fun () -> cval_eval `cvt_m4 [5;1]`) `cvt_m4 [5;1] = 5`;;

(* A match falling through: a precondition. *)
let cvt_m5 = define `cvt_m5 (l:num list) = match l with CONS h t -> h`;;
let cvt_m5_pre = ref TRUTH;;
cval_test "trans_pre m5" (fun () -> cvt_m5_pre := cval_trans_pre "" cvt_m5);;
cval_test_guarded "eval m5" `cvt_m5 [8]` `cval_pre_cvt_m5 [8]`
  (REWRITE_TAC[!cvt_m5_pre; NOT_CONS_NIL]) `cvt_m5 [8] = 8`;;
cval_test_unproved "eval m5 []" `cvt_m5 []` `cval_pre_cvt_m5 []`
  (REWRITE_TAC[!cvt_m5_pre]);;

(* An uncovered clause with a structured result. *)
let cvt_m9 = define `cvt_m9 (l:num list) = match l with CONS h t -> (h, t)`;;
let cvt_m9_pre = ref TRUTH;;
cval_test "trans_pre m9" (fun () -> cvt_m9_pre := cval_trans_pre "" cvt_m9);;
cval_test_guarded "eval m9" `cvt_m9 [8;9]` `cval_pre_cvt_m9 [8;9]`
  (REWRITE_TAC[!cvt_m9_pre; NOT_CONS_NIL]) `cvt_m9 [8;9] = (8,[9])`;;
cval_test_unproved "eval m9 []" `cvt_m9 []` `cval_pre_cvt_m9 []`
  (REWRITE_TAC[!cvt_m9_pre]);;
(* Outside the image: the pair decoder of a number is ARB. *)
cval_test "eval m9 [] result" (fun () ->
  let th = cval_test_antecedent `cvt_m9 []` `cval_pre_cvt_m9 []` in
  if rhs(snd(dest_imp(concl th))) <> `ARB:num#num list`
  then failwith (string_of_thm th));;

(* function, paired abstraction, paired let. *)
let cvt_m6 = define `cvt_m6 (l:num list) = (function [] -> 1 | CONS h t -> h) l`;;
cval_test "trans m6" (fun () -> ignore(cval_trans cvt_m6));;
cval_test_eq "eval m6" (fun () -> cval_eval `cvt_m6 [5]`) `cvt_m6 [5] = 5`;;

let cvt_m7 = define `cvt_m7 (p:num#num) = (\(a,b). a + b) p`;;
cval_test "trans m7" (fun () -> ignore(cval_trans cvt_m7));;
cval_test_eq "eval m7" (fun () -> cval_eval `cvt_m7 (3,4)`) `cvt_m7 (3,4) = 7`;;

let cvt_m8 = define
  `cvt_m8 (p:num#num#num) = let (a,b,c) = p in a * b + c`;;
cval_test "trans m8" (fun () -> ignore(cval_trans cvt_m8));;
cval_test_eq "eval m8" (fun () -> cval_eval `cvt_m8 (2,3,4)`) `cvt_m8 (2,3,4) = 10`;;

cval_test_eq "eval match term"
  (fun () -> cval_eval `match [1;2] with [] -> 0 | CONS h t -> h`)
  `(match [1;2] with [] -> 0 | CONS h t -> h) = 1`;;
cval_test_eq "eval paired lambda"
  (fun () -> cval_eval `(\(a,b). a + b) (2,3)`) `(\(a,b). a + b) (2,3) = 5`;;

cval_test_summary "match";;
