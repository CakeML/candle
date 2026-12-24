(* Tests of candle/cval/cval_literal.ml: the literal of a value, found by
   encoding it with rewriting, is accepted, with a theorem about that literal;
   literals of the wrong shape are rejected. *)

needs "candle/cval/cval_tests/harness.ml";;

let cvtl_shape_INDUCT, cvtl_shape_RECURSION = define_type
  "cvtl_shape = Cvtl_dot | Cvtl_box num int | Cvtl_row (bool list)
             | Cvtl_two cvtl_shape cvtl_shape";;
let cvtl_wrap_INDUCT, cvtl_wrap_RECURSION = define_type
  "cvtl_wrap = Cvtl_wrap (A list) num";;
let cvtl_rose_INDUCT, cvtl_rose_RECURSION = define_type
  "cvtl_rose = Cvtl_rose num (cvtl_rose list)";;
let cvtl_only_INDUCT, cvtl_only_RECURSION = define_type
  "cvtl_only = Cvtl_only (cvtl_only list)";;
let cvtl_lp_INDUCT, cvtl_lp_RECURSION = define_type
  "cvtl_lp = Cvtl_lp1 (num list) ((cvtl_lp # cvtl_lq) list) | Cvtl_lp2 (cvtl_lp + cvtl_lq);
   cvtl_lq = Cvtl_lq1 | Cvtl_lq2 | Cvtl_lq3 (cvtl_lr option);
   cvtl_lr = Cvtl_lr1 | Cvtl_lr2 cvtl_lp A B";;

do_list (fun (n, tm) -> cval_test_literal n tm)
 ["num", `5`; "bool T", `T`; "bool F", `F`; "int neg", `--(&7):int`;
  "int 0", `&0:int`; "unit", `one`; "char", `ASCII F T F F F F F T`;
  "triple", `(3,T,--(&2):int)`; "list", `[1;2;3]`; "nil", `[]:num list`;
  "some", `SOME [T;F]`; "none", `NONE:num option`; "inl", `INL 3:num+bool`;
  "inr", `INR T:num+bool`;
  "mixed", `[INL (1,&2:int); INR [SOME 4]]:((num#int)+(num option)list)list`;
  "constant", `Cvtl_dot`; "arguments", `Cvtl_box 3 (--(&4))`;
  "list argument", `Cvtl_row [T;F;T]`;
  "recursive", `Cvtl_two (Cvtl_two Cvtl_dot (Cvtl_box 1 (&2))) (Cvtl_row [])`;
  "in a list", `[SOME Cvtl_dot; NONE]`;
  "polymorphic", `Cvtl_wrap [1;2] 3`; "polymorphic 2", `Cvtl_wrap [Cvtl_dot] 3`;
  "nested", `Cvtl_rose 1 [Cvtl_rose 2 []; Cvtl_rose 3 [Cvtl_rose 4 []]]`;
  "nested, the list", `[Cvtl_rose 2 []; Cvtl_rose 3 [Cvtl_rose 4 []]]`;
  "same encoding", `Cvtl_only [Cvtl_only []; Cvtl_only [Cvtl_only []]]`;
  "mutual",
  `Cvtl_lp1 [1;2] [Cvtl_lp2 (INL (Cvtl_lp1 [] [])),
                  Cvtl_lq3 (SOME (Cvtl_lr2 (Cvtl_lp2 (INR Cvtl_lq1)) 3 T))]
     :(num,bool)cvtl_lp`];;

do_list (fun (n, ty, v) -> cval_test_not_literal ("not " ^ n) ty v)
 ["num", `:num`, `Cexp_pair (Cexp_num 1) (Cexp_num 2)`;
  "bool", `:bool`, `Cexp_num 2`;
  "int, minus 0", `:int`, `Cexp_pair (Cexp_num 0) (Cexp_num 0)`;
  "int", `:int`, `Cexp_pair (Cexp_num 3) (Cexp_num 1)`;
  "int, pair in pair", `:int`,
  `Cexp_pair (Cexp_pair (Cexp_num 3) (Cexp_num 0)) (Cexp_num 0)`;
  "pair", `:num#num`, `Cexp_num 3`;
  "first component", `:(num#num)#num`, `Cexp_pair (Cexp_num 1) (Cexp_num 2)`;
  "nil", `:num list`, `Cexp_num 1`;
  "end of list", `:num list`, `Cexp_pair (Cexp_num 1) (Cexp_num 5)`;
  "option", `:num option`, `Cexp_pair (Cexp_num 2) (Cexp_num 5)`;
  "sum", `:num+bool`, `Cexp_pair (Cexp_num 1) (Cexp_num 5)`;
  "char", `:char`, `Cexp_num 256`; "unit", `:1`, `Cexp_num 1`;
  "constructor", `:cvtl_shape`, `Cexp_num 7`;
  "constructor 2", `:cvtl_shape`, `Cexp_pair (Cexp_num 9) (Cexp_num 0)`;
  "nested", `:cvtl_rose`,
  `Cexp_pair (Cexp_num 0) (Cexp_pair (Cexp_num 1) (Cexp_pair (Cexp_num 2) (Cexp_num 0)))`;
  "same encoding", `:cvtl_only`, `Cexp_pair (Cexp_num 1) (Cexp_num 0)`;
  "type variable", `:A list`, `Cexp_num 0`];;

(* A named literal in the library's own evaluation. *)
cval_test "trans_literal" (fun () -> ignore(cval_trans_literal "cvtl_lits" `:num list`
  `Cexp_pair (Cexp_num 4) (Cexp_pair (Cexp_num 5) (Cexp_num 0))`));;
cval_test_eq "eval of a literal" (fun () -> cval_eval `LENGTH cvtl_lits + 1`)
  `LENGTH cvtl_lits + 1 = 3`;;

(* One translation, several evaluations. *)
let cvtl_sum = define `cvtl_sum [] n = n /\ cvtl_sum (CONS (h:num) t) n = cvtl_sum t (h + n)`;;
cval_auto_trans cvtl_sum;;
let cvtl_prep = cval_prepare [`l:num list`; `n:num`] `cvtl_sum l (n + 1)`;;
cval_test_eq "eval_with, HOL data" (fun () -> cval_eval_with cvtl_prep
   [cval_from_eval_conv () `cval_from_list Cexp_num [3;4]`; REFL `Cexp_num 5`])
  `Cexp_num (cvtl_sum [3;4] (5 + 1)) = Cexp_num 13`;;
cval_test_eq "eval_with, literal" (fun () -> cval_eval_with cvtl_prep
   [cval_literal `:num list` `Cexp_pair (Cexp_num 9) (Cexp_num 0)`; REFL `Cexp_num 0`])
  `Cexp_num (cvtl_sum (cval_to_list cval_c2n (Cexp_pair (Cexp_num 9) (Cexp_num 0))) (0 + 1)) =
   Cexp_num 10`;;
cval_test "prepare, precondition" (fun () ->
  if can (cval_prepare [`l:num list`]) `HD l + 1` then failwith "accepted");;

cval_test_summary "literal";;
