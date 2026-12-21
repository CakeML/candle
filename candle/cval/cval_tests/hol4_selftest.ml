(* HOL4's src/num/theories/cv_compute/selftest.sml: the compute primitive on
   a factorial over :cval, and existence of tail-recursive functions.
   HOL4's tailrecLib is HOL Light's recursion package (define.ml). *)

needs "candle/cval/cval_tests/harness.ml";;
needs "candle/cval/cval_tests/hol4_harness.ml";;

(* Lines 8-31: factc, by well-founded recursion on the size of its argument.
   HOL4 builds it with WFREC and proves the recursion equation by hand; here
   HOL Light's recursion package with the measure cval_sum_size (HOL4's
   cv_size). *)
let cvh_factc = cval_define "cvh_factc"
  `cvh_factc n = Cexp_if (Cexp_less n (Cexp_num 1)) (Cexp_num 1)
                   (Cexp_mul n (cvh_factc (Cexp_sub n (Cexp_num 1))))`
  (Some (cvh_wf_tac `cval_sum_size`));;

(* Lines 33-62: factc n by the compute primitive against the factorial
   computed in OCaml. *)
let rec cvh_ml_fact n = if n < 1 then num 1 else num n */ cvh_ml_fact (n - 1);;

let cvh_test_factc n =
  let tm = mk_comb(`cvh_factc`, mk_comb(`Cexp_num`, mk_small_numeral n)) in
  cval_test_eq ("factc " ^ string_of_int n)
    (fun () -> compute [SPEC_ALL cvh_factc] tm)
    (mk_eq(tm, mk_comb(`Cexp_num`, mk_numeral(cvh_ml_fact n))));;

do_list cvh_test_factc [0; 1; 5; 10; 13; 74; 157; 180];;

(* Lines 64-70: tail-recursive Fibonacci exists, with no termination
   argument. HOL4's prove_tailrec_exists is HOL Light's
   prove_general_recursive_function_exists. *)
cval_test_eq "tailrecursive fibonacci"
  (fun () -> prove_general_recursive_function_exists
     `?fib. !A N x. fib A N x = if x = 0 then A else fib (N + A) A (x - 1)`)
  `?fib. !A N x. fib A N x = if x = 0 then A else fib (N + A) A (x - 1)`;;

(* Lines 72-90: mutually tail-recursive even/odd over :num and over :cval.
   Excluded: HOL Light's recursion package defines one function at a time
   (pure_prove_recursive_function_exists on ?od ev. .. fails with
   "dest_eq"); the cval library merges a mutual family into one function
   (cval_trans_mutual, tested in mutual.ml and hol4_auto_selftest.ml). *)

cval_test_summary "hol4_selftest";;
