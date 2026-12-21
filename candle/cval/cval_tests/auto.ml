(* Tests of cval_auto_trans: definitions found among new_recursive_definition
   results, specialisation of function arguments (inst_ho_args), function-
   valued clauses (adjust_def), constants, and rejected higher-order
   definitions. *)

needs "candle/cval/cval_tests/harness.ml";;

(* A dependency defined by new_recursive_definition. *)
let cvt_nrd = new_recursive_definition list_RECURSION
  `(cvt_nrd [] = 0) /\ (cvt_nrd (CONS h t) = h + cvt_nrd t)`;;
let cvt_nrd_use = define `cvt_nrd_use l = cvt_nrd l + 1`;;
cval_test "auto nrd" (fun () -> ignore(cval_auto_trans cvt_nrd_use));;
cval_test_eq "eval nrd" (fun () -> cval_eval `cvt_nrd_use [1;2;3]`)
  `cvt_nrd_use [1;2;3] = 7`;;

(* MAP with a lambda that mentions a free variable. *)
let cvt_addall = define `cvt_addall k l = MAP (\x. x + k) l`;;
cval_test "auto MAP lambda" (fun () -> ignore(cval_auto_trans cvt_addall));;
cval_test_eq "eval MAP lambda" (fun () -> cval_eval `cvt_addall 10 [1;2]`)
  `cvt_addall 10 [1;2] = [11;12]`;;

(* A second specialisation of MAP, then reuse of the first. *)
let cvt_dblall = define `cvt_dblall l = MAP (\x. 2 * x) l`;;
cval_test "auto MAP second" (fun () -> ignore(cval_auto_trans cvt_dblall));;
cval_test_eq "eval MAP second" (fun () -> cval_eval `cvt_dblall [1;2]`)
  `cvt_dblall [1;2] = [2;4]`;;
let cvt_addall2 = define `cvt_addall2 l = MAP (\x. x + 3) (cvt_addall 1 l)`;;
cval_test "auto MAP reuse" (fun () -> ignore(cval_auto_trans cvt_addall2));;
cval_test_eq "eval MAP reuse" (fun () -> cval_eval `cvt_addall2 [1]`)
  `cvt_addall2 [1] = [5]`;;

(* MAP with a paired lambda (inst_ho_args reduces by paired beta, as HOL4's  *)
(* PBETA_CONV). *)
let cvt_sumall = define `cvt_sumall (l:(num#num)list) = MAP (\(a,b). a + b) l`;;
cval_test "auto MAP paired lambda" (fun () -> ignore(cval_auto_trans cvt_sumall));;
cval_test_eq "eval MAP paired lambda" (fun () -> cval_eval `cvt_sumall [(1,2);(3,4)]`)
  `cvt_sumall [(1,2);(3,4)] = [3;7]`;;

(* MAP with a lambda over two let-bound variables of different types: the    *)
(* specialisation's arguments are distinct variables of the same name, in    *)
(* its equation and in the assumption for its recursive call. No earlier     *)
(* specialisation matches this lambda.                                       *)
let cvt_letsall = define
 `cvt_letsall (l:num list) =
    let a = LENGTH l in let t = REVERSE l in MAP (\x. a * x + LENGTH t) l`;;
cval_test "auto MAP over let-bound variables"
  (fun () -> ignore(cval_auto_trans cvt_letsall));;
cval_test_eq "eval MAP over let-bound variables"
  (fun () -> cval_eval `cvt_letsall [1;2]`) `cvt_letsall [1;2] = [4;6]`;;

(* FILTER with a predicate, ITLIST with a constant function. *)
let cvt_evens = define `cvt_evens l = FILTER (\x. EVEN x) l`;;
cval_test "auto FILTER" (fun () -> ignore(cval_auto_trans cvt_evens));;
cval_test_eq "eval FILTER" (fun () -> cval_eval `cvt_evens [1;2;3;4]`)
  `cvt_evens [1;2;3;4] = [2;4]`;;
let cvt_itsum = define `cvt_itsum l = ITLIST (+) l 0`;;
cval_test "auto ITLIST" (fun () -> ignore(cval_auto_trans cvt_itsum));;
cval_test_eq "eval ITLIST" (fun () -> cval_eval `cvt_itsum [1;2;3]`)
  `cvt_itsum [1;2;3] = 6`;;

(* A function-valued clause. *)
let cvt_fv = new_recursive_definition list_RECURSION
  `(cvt_fv [] = \n. n) /\ (cvt_fv (CONS h t) = \n. h + cvt_fv t n)`;;
cval_test "trans function-valued" (fun () -> ignore(cval_trans cvt_fv));;
cval_test_eq "eval function-valued" (fun () -> cval_eval `cvt_fv [1;2] 3`)
  `cvt_fv [1;2] 3 = 6`;;

(* Constants: a literal, and a computed value. *)
let cvt_k1 = define `cvt_k1 = 7`;;
let cvt_k2 = define `cvt_k2 = cvt_k1 * cvt_k1 + 1`;;
let cvt_kuse = define `cvt_kuse n = n + cvt_k2`;;
cval_test "auto constants" (fun () -> ignore(cval_auto_trans cvt_kuse));;
cval_test_eq "eval constants" (fun () -> cval_eval `cvt_kuse 1`)
  `cvt_kuse 1 = 51`;;

(* A higher-order argument is rejected with a message. *)
let cvt_ho = define `cvt_ho (f:num->num) x = f x`;;
cval_test "trans higher-order rejected" (fun () ->
  try ignore(cval_trans cvt_ho); failwith "translated"
  with Failure s ->
    if String.length s < 30 || String.sub s 0 30 <> "cval_trans: the definition of "
    then failwith s);;

(* cval_eval_pat, from HOL4's examples/cv_compute/cv_eval_exampleScript.sml
   (10000 reduced to 100). *)
let cvt_pat_test = define
  `cvt_pat_test n = if n = 0 then NONE else SOME (n+1, n+2, REPLICATE n T)`;;
cval_test "trans pat_test" (fun () -> ignore(cval_auto_trans cvt_pat_test));;
cval_test "eval_pat some tuple" (fun () ->
  let th = cval_eval_pat
             (Cval_some (Cval_tuple [Cval_eval (REWRITE_CONV[cval_c2n_def]);
                                     Cval_raw; Cval_name "cvt_big_replicate"]))
             `cvt_pat_test 100` in
  if concl th <> `cvt_pat_test 100 =
                  SOME (101, cval_c2n (Cexp_num 102), cvt_big_replicate)`
  then failwith (string_of_thm th));;
let cvt_blen = define `cvt_blen (l:bool list) = LENGTH l`;;
cval_test "trans blen" (fun () -> ignore(cval_auto_trans cvt_blen));;
cval_test_eq "eval named value" (fun () -> cval_eval `cvt_blen cvt_big_replicate`)
  `cvt_blen cvt_big_replicate = 100`;;
cval_test "eval_raw" (fun () ->
  let th = cval_eval_raw `cvt_blen [T;F]` in
  if concl th <> `cvt_blen [T;F] = cval_c2n (Cexp_num 2)`
  then failwith (string_of_thm th));;

(* cval_trans_deep_embedding. *)
let cvt_deep = define `cvt_deep = [T;T;F]`;;
cval_test "deep embedding" (fun () ->
  cval_trans_deep_embedding (cval_from_eval_conv ()) cvt_deep);;
cval_test_eq "eval deep embedding" (fun () -> cval_eval `cvt_blen cvt_deep`)
  `cvt_blen cvt_deep = 3`;;

(* cval_measure_args: only the marked argument's measure is tried. *)
let cvt_ma = define
  `cvt_ma a n = if n = 0 then a else 1 + cvt_ma (a + 1) (n - 1)`;;
cval_test "measure_args wrong argument" (fun () ->
  if can cval_trans (cval_measure_args [0] cvt_ma) then failwith "translated");;
cval_test "measure_args" (fun () ->
  ignore(cval_trans (cval_measure_args [1] cvt_ma)));;
cval_test_eq "eval measure_args" (fun () -> cval_eval `cvt_ma 3 4`)
  `cvt_ma 3 4 = 11`;;

(* A second, different encoding of a type is rejected (HOL4's is_clash). *)
let CVT_FROM_TO_UNIT2 = prove
 (`cval_from_to (\x:1. Cexp_num 1) (\c. one)`,
  REWRITE_TAC[cval_from_to_def] THEN MATCH_ACCEPT_TAC(GSYM one));;
cval_test "from_to clash rejected" (fun () ->
  if can (cval_from_to_add "cvt_unit2") CVT_FROM_TO_UNIT2
  then failwith "added");;

(* A tail-recursive function with no termination argument (HOL4's
   tailrecLib): defined, and evaluated under its precondition. *)
let cvt_up = define `cvt_up n = if 10 <= n then n else cvt_up (n + 1)`;;
let cvt_up_pre = ref TRUTH;;
cval_test "trans_pre tail recursion" (fun () -> cvt_up_pre := cval_trans_pre "" cvt_up);;
cval_test_guarded "eval tail recursion" `cvt_up 7` `cval_pre_cvt_up 7`
  (cval_test_pre_tac [!cvt_up_pre] []) `cvt_up 7 = 10`;;

(* A function-valued result applied to more arguments than its definition
   takes: translating the function does not cover the use, and the
   automatic translation stops rather than asking for it again. *)
let cvt_pick = define
  `cvt_pick (a:A) b 0 = a /\ cvt_pick (a:A) b (SUC n) = b`;;
let cvt_step = define `cvt_step = cvt_pick SUC PRE`;;
let cvt_use_step = define `cvt_use_step k n = cvt_step k n + 1`;;
cval_test "auto_trans stops on an uncovered use" (fun () ->
  let k = "does not cover this use" in
  let contains s =
    let n = String.length k in
    let rec has i = i + n <= String.length s &&
                    (String.sub s i n = k || has (i + 1)) in
    has 0 in
  match (try ignore(cval_auto_trans cvt_use_step); None
         with Failure s -> Some s) with
    Some s when contains s -> ()
  | Some s -> failwith ("wrong failure: " ^ s)
  | None -> failwith "translated");;

(* A constant defined by a lambda, needed by an automatic translation: it    *)
(* is translated as a function of an argument (HOL4's preprocess_def).       *)
let cvt_lk = new_definition `cvt_lk = \x. x + 1`;;
let cvt_uselk = define `cvt_uselk n = cvt_lk n * 2`;;
cval_test "auto_trans needs a lambda constant" (fun () ->
  ignore(cval_auto_trans cvt_uselk));;
cval_test_eq "eval lambda constant" (fun () -> cval_eval `cvt_uselk 3`)
  `cvt_uselk 3 = 8`;;

(* The progress messages at Cval_verbose: an automatic translation that     *)
(* translates a callee first, and evaluation by each kind of pattern.       *)
let cval_test_verbose name f =
  cval_test name (fun () ->
    cval_verbosity_level := Cval_verbose;
    let r = try f () with e -> (cval_verbosity_level := Cval_quiet; raise e) in
    cval_verbosity_level := Cval_quiet; r);;
let cvt_vsq = define `cvt_vsq n = n * n`;;
let cvt_vsum = define `cvt_vsum n = cvt_vsq n + cvt_vsq (n + 1)`;;
cval_test_verbose "verbose: auto_trans" (fun () ->
  ignore(cval_auto_trans cvt_vsum));;
cval_test_verbose "verbose: eval" (fun () ->
  let th = cval_eval `cvt_vsum 3` in
  if not (aconv (concl th) `cvt_vsum 3 = 25`) then failwith (string_of_thm th));;
cval_test_verbose "verbose: eval_pat raw" (fun () ->
  ignore(cval_eval_pat Cval_raw `cvt_vsum 3`));;
cval_test_verbose "verbose: eval_pat name" (fun () ->
  ignore(cval_eval_pat (Cval_name "cvt_vres") `cvt_vsum 3`));;

cval_test_summary "auto";;
