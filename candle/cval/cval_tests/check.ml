(* ========================================================================= *)
(* The tests of the cval library, in one session. From Candle's root, after  *)
(* hol.ml:                                                                   *)
(*                                                                           *)
(*   loadt "candle/cval/cval_tests/check.ml";;                               *)
(*                                                                           *)
(* Each check prints "CVAL-TEST ok <name>" or "CVAL-TEST FAIL <name>: ...",  *)
(* each file "CVAL-TEST <file> failed: [...]". The tests passed when the     *)
(* last lines read "CVAL-CHECK failed: []" and "CVAL-CHECK done".            *)
(* ========================================================================= *)

(* Candle's own tests of the library, part by part. *)
loadt "candle/cval/cval_tests/prim.ml";;
loadt "candle/cval/cval_tests/trans.ml";;
loadt "candle/cval/cval_tests/std.ml";;
loadt "candle/cval/cval_tests/match.ml";;
loadt "candle/cval/cval_tests/mutual.ml";;
loadt "candle/cval/cval_tests/dtype.ml";;
loadt "candle/cval/cval_tests/int.ml";;
loadt "candle/cval/cval_tests/auto.ml";;
loadt "candle/cval/cval_tests/literal.ml";;

(* HOL4's tests and examples of cv_compute, ported. *)
loadt "candle/cval/cval_tests/hol4_selftest.ml";;
loadt "candle/cval/cval_tests/hol4_auto_selftest.ml";;
loadt "candle/cval/cval_tests/hol4_examples.ml";;
loadt "candle/cval/cval_tests/hol4_finite_fun.ml";;
loadt "candle/cval/cval_tests/hol4_gol.ml";;
loadt "candle/cval/cval_tests/hol4_theory_tests.ml";;

(* Machine words; loads Library/words.ml. *)
loadt "candle/cval/cval_tests/word.ml";;

print_string ("CVAL-CHECK checks " ^ string_of_int !cval_test_count ^ "\n");;
print_string ("CVAL-CHECK failed: [" ^
              String.concat "; " !cval_test_failed_all ^ "]\n");;
print_string ("CVAL-CHECK axioms " ^
              string_of_int (length (axioms ())) ^ "\n");;
print_string "CVAL-CHECK done\n";;
