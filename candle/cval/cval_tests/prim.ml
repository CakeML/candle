(* Tests of the cval library's base, define, type, rep and prim parts. *)

needs "candle/cval/cval_tests/harness.ml";;

(* The primitive computes with the library's exponentiation. *)
cval_test_eq "exp"
  (fun () -> compute [SPEC_ALL CVAL_EXP_EQ] `cval_exp (Cexp_num 3) (Cexp_num 5)`)
  `cval_exp (Cexp_num 3) (Cexp_num 5) = Cexp_num 243`;;

(* from/to lookup. *)
cval_test "from_for" (fun () ->
  let f = cval_from_for `:((num#bool)list)option` in
  if f <> `cval_from_option (cval_from_list (cval_from_pair Cexp_num cval_b2c))`
  then failwith (string_of_term f));;

cval_test "from_to tyvar" (fun () ->
  let th = cval_from_to_for `:A list` in
  if hyp th <> [`cval_from_to (f_A:A->cval) t_A`]
  then failwith (string_of_thm th));;

(* Rep theorems by lookup. *)
cval_test "tm_to_cv arith" (fun () ->
  let th = cval_tm_to_cv [] `(x + 2 * y) DIV 3 < x` in
  let c = cval_rep_cv_tm (concl th) in
  if not (aconv c `Cexp_less (Cexp_div (Cexp_add (Cexp_num x)
                     (Cexp_mul (Cexp_num 2) (Cexp_num y))) (Cexp_num 3))
                     (Cexp_num x)`)
  then failwith (string_of_thm th));;

cval_test "tm_to_cv if" (fun () ->
  let th = cval_tm_to_cv [] `if x = 0 /\ ~b then x + 1 else MIN x 7` in
  if hyp th <> [] then failwith (string_of_thm th));;

(* A recursive :cval function with a termination proof. *)
let cval_test_fact = cval_define "cval_test_fact"
  `cval_test_fact n =
     Cexp_if (Cexp_less (Cexp_num 0) n)
       (Cexp_mul n (cval_test_fact (Cexp_sub n (Cexp_num 1)))) (Cexp_num 1)` None;;

cval_test_eq "define fact"
  (fun () -> compute [SPEC_ALL cval_test_fact] `cval_test_fact (Cexp_num 10)`)
  `cval_test_fact (Cexp_num 10) = Cexp_num 3628800`;;

(* A tail-recursive one needs no termination argument. *)
let cval_test_loop = cval_define "cval_test_loop"
  `cval_test_loop n acc =
     Cexp_if n (cval_test_loop (Cexp_sub n (Cexp_num 1)) (Cexp_add acc n)) acc`
  None;;

cval_test_eq "define tail"
  (fun () -> compute [SPEC_ALL cval_test_loop]
               `cval_test_loop (Cexp_num 100) (Cexp_num 0)`)
  `cval_test_loop (Cexp_num 100) (Cexp_num 0) = Cexp_num 5050`;;

cval_test_summary "prim";;
