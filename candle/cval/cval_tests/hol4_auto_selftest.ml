(* HOL4's src/num/theories/cv_compute/automation/selftest.sml, in its order.
   Excluded items are listed in comments where they stand. *)

needs "candle/cval/cval_tests/harness.ml";;
needs "candle/cval/cval_tests/hol4_harness.ml";;

(* Lines 10-37: exp_mod_binary, exp_mod_step and their reuse. Excluded: not
   in HOL Light. *)

(* ------------------------------------------------------------------------- *)
(* Testing only cv_type (lines 39-104).                                      *)
(* ------------------------------------------------------------------------- *)

(* Lines 43-54: the family a/b/c nests list at (a # b) list and at a # b:
   the accepted deficit. dtype.ml tests an adapted family. *)
let cvh_a_INDUCT, cvh_a_RECURSION = define_type
  "cvh_a = Cvh_A1 (num list) (((cvh_a # cvh_b) list) list) | Cvh_A2 ((cvh_a + cvh_b) list);
   cvh_b = Cvh_B1 | Cvh_B2 | Cvh_B3 (cvh_c option);
   cvh_c = Cvh_C1 | Cvh_C2 cvh_a A B";;
cvh_nested_deficit "a/b/c (deficit)" `:(D,C)cvh_b`;;

(* Lines 56-61: tree nests list at tree and at (tree list + bool) option:
   the accepted deficit. *)
let cvh_tree_INDUCT, cvh_tree_RECURSION = define_type
  "cvh_tree = Cvh_Leaf | Cvh_Branch (((((cvh_tree list) + bool) option)) list)";;
cvh_nested_deficit "tree (deficit)" `:cvh_tree`;;

(* Lines 63-69: from_to_thm_for defines the encodings a type needs. *)
let cvh_ztree_INDUCT, cvh_ztree_RECURSION = define_type
  "cvh_ztree = Cvh_ZTip | Cvh_ZLink (cvh_ztree option) | Cvh_ZFork ((cvh_ztree option) list)";;
cval_test "ztree from_to_for" (fun () ->
  let th = cval_from_to_for `:cvh_ztree` in
  if hyp th <> [] then failwith (string_of_thm th));;

(* Lines 71-75. *)
let cvh_t1_INDUCT, cvh_t1_RECURSION = define_type
  "cvh_t1 = Cvh_T1 num (cvh_t1 list)";;
cval_test "t1 define_from_to" (fun () -> cval_define_from_to `:cvh_t1`);;

(* Lines 77-87: word_tree. In word.ml (cvw_word_tree), which loads words. *)
(* Lines 89-92: sptree. Excluded: accepted deficit (sptree). *)

(* Lines 94-104: datatypes used below (prog at line 350). *)
let cvh_op_INDUCT, cvh_op_RECURSION = define_type "cvh_op = Cvh_Add | Cvh_Sub";;
let cvh_exp_INDUCT, cvh_exp_RECURSION = define_type
  "cvh_exp = Cvh_eVar string | Cvh_eConst int | Cvh_eOp cvh_op (cvh_exp list)";;
let cvh_prog_INDUCT, cvh_prog_RECURSION = define_type
  "cvh_prog = Cvh_Skip | Cvh_Seq cvh_prog cvh_prog | Cvh_Assign string cvh_exp";;

(* ------------------------------------------------------------------------- *)
(* Testing full cv_trans automation (lines 106-).                            *)
(* ------------------------------------------------------------------------- *)

(* Lines 115-126: mutual recursion through a list of the type. *)
let cvh_xx_yy_INDUCT, cvh_xx_yy_RECURSION = define_type
  "cvh_xx_yy = Cvh_XX cvh_xx_yy | Cvh_YY (cvh_xx_yy list)";;
let cvh_xx_yy_depth = new_recursive_definition cvh_xx_yy_RECURSION
  `(cvh_xx_yy_depth (Cvh_XX x) = cvh_xx_yy_depth x) /\
   (cvh_xx_yy_depth (Cvh_YY xs) = cvh_xx_yy_depth_list xs) /\
   (cvh_xx_yy_depth_list [] = 0) /\
   (cvh_xx_yy_depth_list (CONS y ys) = cvh_xx_yy_depth y + cvh_xx_yy_depth_list ys)`;;
cval_test "trans xx_yy_depth" (fun () -> ignore(cval_trans cvh_xx_yy_depth));;
cval_test_eq "eval xx_yy_depth"
  (fun () -> cval_eval `cvh_xx_yy_depth (Cvh_YY [Cvh_XX (Cvh_YY []); Cvh_YY []])`)
  `cvh_xx_yy_depth (Cvh_YY [Cvh_XX (Cvh_YY []); Cvh_YY []]) = 0`;;

(* Lines 128-132. *)
let cvh_add1 = define `cvh_add1 a xs = MAP (\x. x + a) xs`;;
cval_test "auto add1" (fun () -> ignore(cval_auto_trans cvh_add1));;
cval_test_eq "eval add1" (fun () -> cval_eval `cvh_add1 2 [1;5]`)
  `cvh_add1 2 [1;5] = [3;7]`;;

(* Lines 134-152: GENLIST through an inlined accumulator form. Adapted: HOL
   Light's GENLIST is list_of_seq, whose accumulator form and inline theorem
   are the library's (cval_genlist, CVAL_LIST_OF_SEQ_GENLIST), so the user's
   genlist and genlist_eq_GENLIST are not restated. *)
let cvh_mult_table = define
  `cvh_mult_table n = list_of_seq (\i. list_of_seq (\j. i * j) n) n`;;
cval_test "auto mult_table" (fun () -> ignore(cval_auto_trans cvh_mult_table));;
cval_test_eq "eval mult_table" (fun () -> cval_eval `cvh_mult_table 3`)
  `cvh_mult_table 3 = [[0;0;0];[0;1;2];[0;2;4]]`;;

(* Lines 154-174: records. Adapted: HOL Light has no record types; a record
   is a one-constructor datatype with selector functions. *)
let cvh_rec_INDUCT, cvh_rec_RECURSION = define_type
  "cvh_rec = Cvh_rec num num (cvh_rec list)";;
let cvh_abc = define `cvh_abc (Cvh_rec a d r) = a`;;
let cvh_def = define `cvh_def (Cvh_rec a d r) = d`;;
let cvh_rest = define `cvh_rest (Cvh_rec a d r) = r`;;
let cvh_rec_test1 = define `cvh_rec_test1 r = cvh_abc r + 1`;;
cval_test "auto rec_test1" (fun () -> ignore(cval_auto_trans cvh_rec_test1));;
let cvh_rec_test2 = define
  `cvh_rec_test2 r = Cvh_rec (cvh_abc r) (cvh_def r) (CONS r (cvh_rest r))`;;
cval_test "auto rec_test2" (fun () -> ignore(cval_auto_trans cvh_rec_test2));;
let cvh_rec_test3 = define `cvh_rec_test3 r = Cvh_rec 4 45 (cvh_rest r)`;;
cval_test "auto rec_test3" (fun () -> ignore(cval_auto_trans cvh_rec_test3));;
cval_test_eq "eval rec_test2"
  (fun () -> cval_eval `cvh_rec_test2 (Cvh_rec 1 2 [])`)
  `cvh_rec_test2 (Cvh_rec 1 2 []) = Cvh_rec 1 2 [Cvh_rec 1 2 []]`;;

(* Lines 176-188: a record with a unit field. *)
let cvh_ur_INDUCT, cvh_ur_RECURSION = define_type "cvh_ur = Cvh_ur 1 num";;
let cvh_ur_num = define `cvh_ur_num (Cvh_ur u n) = n`;;
let cvh_unit_record_select = define
  `cvh_unit_record_select (r:cvh_ur) = cvh_ur_num r`;;
cval_test "auto unit_record_select"
  (fun () -> ignore(cval_auto_trans cvh_unit_record_select));;
cval_test_eq "cv_eval record with unit field"
  (fun () -> cval_eval `cvh_unit_record_select (Cvh_ur one 17)`)
  `cvh_unit_record_select (Cvh_ur one 17) = 17`;;

(* Lines 190-206: a record with int, list, unit and num fields. *)
let cvh_mur_INDUCT, cvh_mur_RECURSION = define_type
  "cvh_mur = Cvh_mur int (num list) 1 num";;
let cvh_mur_int = define `cvh_mur_int (Cvh_mur i l u n) = i`;;
let cvh_mur_list = define `cvh_mur_list (Cvh_mur i l u n) = l`;;
let cvh_mur_num = define `cvh_mur_num (Cvh_mur i l u n) = n`;;
let cvh_mixed_unit_record_select = define
  `cvh_mixed_unit_record_select (r:cvh_mur) =
     (cvh_mur_int r, cvh_mur_list r, cvh_mur_num r)`;;
cval_test "auto mixed_unit_record_select"
  (fun () -> ignore(cval_auto_trans cvh_mixed_unit_record_select));;
cval_test_eq "cv_eval mixed record with unit field"
  (fun () -> cval_eval `cvh_mixed_unit_record_select (Cvh_mur (-- &3) [2;5] one 19)`)
  `cvh_mixed_unit_record_select (Cvh_mur (-- &3) [2;5] one 19) = (-- &3, [2;5], 19)`;;

(* Lines 208-241: total and partial translations; ARB; a function given by
   a conditional specification. *)
let cvh_fac = define `cvh_fac (n:num) = if n = 0 then 1 else n * cvh_fac (n - 1)`;;
let cvh_inc = define `cvh_inc n = n + 1`;;
let cvh_risky = define `cvh_risky n = if n = 0 then (ARB:num) else n + 1`;;
let cvh_foo = define
  `cvh_foo (n:num) k i = if n = 0 then k + i + 1 else
                         if 500 < n then ARB else n * cvh_foo (n - 1) i k`;;
let cvh_use_foo = define `cvh_use_foo n = cvh_foo 1 (n + 2) 3`;;
let cvh_cond_sub = new_specification ["cvh_cond_sub"]
  (prove(`?f. !n. ~(n = 0) ==> f n = n - 1`,
         EXISTS_TAC `\n. n - 1` THEN REWRITE_TAC[]));;
let cvh_inc_thm = ref TRUTH;;
cval_test "trans fac" (fun () -> ignore(cval_trans cvh_fac));;
let cvh_foo_pre = ref TRUTH;;
cval_test "trans_pre foo" (fun () -> cvh_foo_pre := cval_trans_pre "" cvh_foo);;
let cvh_use_foo_pre = ref TRUTH;;
cval_test "trans_pre use_foo" (fun () ->
  cvh_use_foo_pre := cval_trans_pre "" cvh_use_foo);;
cval_test "trans_pre risky" (fun () -> ignore(cval_trans_pre "" cvh_risky));;
cval_test "trans inc" (fun () -> cvh_inc_thm := cval_trans cvh_inc);;
cval_test "trans_pre cond_sub" (fun () -> ignore(cval_trans_pre "" cvh_cond_sub));;
cval_test_eq "eval fac" (fun () -> cval_eval `cvh_fac 5`) `cvh_fac 5 = 120`;;
cval_test_guarded "eval use_foo" `cvh_use_foo 1` `cval_pre_cvh_use_foo 1`
  (cval_test_pre_tac [!cvh_use_foo_pre; !cvh_foo_pre] [])
  `cvh_use_foo 1 = 7`;;

(* Lines 243-251. *)
let cvh_a_type_INDUCT, cvh_a_type_RECURSION = define_type
  "cvh_a_type = Cvh_A_cons | Cvh_B_cons | Cvh_C_cons num num | Cvh_D_cons (cvh_a_type list)";;
let cvh_a_fun = define `cvh_a_fun n = Cvh_D_cons [Cvh_A_cons; Cvh_C_cons n 5]`;;
cval_test "trans a_fun" (fun () -> ignore(cval_trans cvh_a_fun));;
cval_test_eq "eval a_fun" (fun () -> cval_eval `cvh_a_fun 2`)
  `cvh_a_fun 2 = Cvh_D_cons [Cvh_A_cons; Cvh_C_cons 2 5]`;;

(* Lines 255-261: datatypes only in HOL4; their encodings are defined here. *)
let cvh_b_type_INDUCT, cvh_b_type_RECURSION = define_type
  "cvh_b_type = Cvh_b1 | Cvh_b2 | Cvh_b3 | Cvh_b4 | Cvh_b5 | Cvh_b6 | Cvh_b7";;
let cvh_c_type_INDUCT, cvh_c_type_RECURSION = define_type
  "cvh_c_type = Cvh_c1 num | Cvh_c2 cvh_c_type | Cvh_c3 cvh_c_type";;
cval_test "b_type c_type encodings" (fun () ->
  cval_define_from_to `:cvh_b_type`; cval_define_from_to `:cvh_c_type`);;

(* Lines 263-268: recursion inside a case expression (HOL Light's match). *)
let cvh_num_sum = define
  `cvh_num_sum ns = match ns with [] -> 0 | CONS n ns -> n + cvh_num_sum ns`;;
cval_test "trans num_sum" (fun () -> ignore(cval_trans cvh_num_sum));;
cval_test_eq "eval num_sum" (fun () -> cval_eval `cvh_num_sum [1;2;3]`)
  `cvh_num_sum [1;2;3] = 6`;;

(* Lines 269-271: the library's translation of LENGTH replaced by one of
   LENGTH's own definition. *)
cval_test "delete LENGTH translation" (fun () -> cval_rep_delete "cval_fn_LENGTH");;
cval_test "trans LENGTH" (fun () -> ignore(cval_trans LENGTH));;
cval_test_eq "eval LENGTH" (fun () -> cval_eval `LENGTH [T;F]`) `LENGTH [T;F] = 2`;;

(* Lines 274-286, 304: a chain of definitions translated automatically. *)
let cvh_f1 = define `cvh_f1 (n:num) = 1`;;
let cvh_f2 = define `cvh_f2 n = cvh_f1 n`;;
let cvh_f3 = define `cvh_f3 n = cvh_f2 n`;;
cval_test "auto f3" (fun () -> ignore(cval_auto_trans cvh_f3));;

(* Lines 288-296: fw1, fw2. In word.ml (cvw_inc, cvw_inc8). *)

(* Lines 298-302: a string literal. *)
let cvh_hello = define `cvh_hello xs = APPEND "HELLO!" xs`;;
cval_test "auto hello" (fun () -> ignore(cval_auto_trans cvh_hello));;
cval_test_eq "eval hello" (fun () -> cval_eval `cvh_hello "x"`)
  `cvh_hello "x" = "HELLO!x"`;;

cval_test_eq "eval f3" (fun () -> cval_eval `cvh_f3 (1 + 2)`) `cvh_f3 (1 + 2) = 1`;;

(* Lines 306-322: even/odd with a precondition, proved total by the user and
   registered (HOL4's [cv_pre]); then evaluation. HOL Light's define takes
   one function: the pair comes from new_specification. *)
let cvh_even = new_specification ["cvh_even"; "cvh_odd"]
  (prove(`?ev od. (ev 0 <=> T) /\ (!n. ev (SUC n) <=> od n) /\
                  (od 0 <=> F) /\ (!n. od (SUC n) <=> ev n)`,
         EXISTS_TAC `EVEN` THEN EXISTS_TAC `ODD` THEN
         REWRITE_TAC[EVEN; ODD; NOT_EVEN; NOT_ODD]));;
let cvh_even_pre = ref TRUTH and cvh_even_pre_added = ref false;;
cval_test "trans_pre even" (fun () ->
  cvh_even_pre := cval_trans_pre "" cvh_even);;
cval_test "even_pre total" (fun () ->
  let th = prove(`!n. cval_pre_cvh_even n /\ cval_pre_cvh_odd n`,
    INDUCT_TAC THEN ONCE_REWRITE_TAC[!cvh_even_pre] THEN
    REWRITE_TAC[SUC_INJ; ARITH_RULE `!n. ~(0 = SUC n)`; FORALL_UNWIND_THM1] THEN
    ASM_REWRITE_TAC[]) in
  cval_pre_add (EQT_INTRO (CONJUNCT1 (SPEC `n:num` th)));
  cval_pre_add (EQT_INTRO (CONJUNCT2 (SPEC `n:num` th)));
  cvh_even_pre_added := true);;
cval_test_eq "eval even 10" (fun () -> cval_eval `cvh_even 10`) `cvh_even 10 <=> T`;;
(* Without the registered precondition, cval_eval would leave the antecedent
   cval_pre_cvh_even 999999. *)
cval_test_eq "eval even 999999"
  (fun () -> if not !cvh_even_pre_added
             then failwith "precondition not registered"
             else cval_eval `cvh_even 999999`)
  `cvh_even 999999 <=> F`;;

(* Lines 324-328: a unit component. *)
let cvh_test_u2 = define `cvh_test_u2 n = (n + 1, one)`;;
cval_test "trans test_u2" (fun () -> ignore(cval_trans cvh_test_u2));;
cval_test_eq "eval test_u2" (fun () -> cval_eval `cvh_test_u2 1`)
  `cvh_test_u2 1 = (2, one)`;;

(* Lines 330-334: a constructor with a function argument has no encoding. *)
let cvh_rose_INDUCT, cvh_rose_RECURSION = define_type
  "cvh_rose = Cvh_RoseTree (num->num) (cvh_rose list)";;
cvh_fails "rep_for RoseTree fails"
  (fun () -> cval_rep_for [] `Cvh_RoseTree (\i. i) []`);;

(* Lines 336-341: a constant equal to a function. Adapted: HOL Light has no
   K combinator; cvh_k is defined as K is. *)
let cvh_k = define `cvh_k (x:A) (y:B) = x`;;
let cvh_missing_arg = define `cvh_missing_arg = (cvh_k:A->B->A)`;;
cval_test "trans K" (fun () -> ignore(cval_trans cvh_k));;
cval_test "trans missing_arg" (fun () -> ignore(cval_trans cvh_missing_arg));;
cval_test_eq "eval missing_arg" (fun () -> cval_eval `cvh_missing_arg 3 T`)
  `cvh_missing_arg 3 T = 3`;;

(* Lines 343-348: a higher-order definition is rejected. *)
let cvh_apply_list = define
  `(cvh_apply_list [] (x:A) = x) /\
   (cvh_apply_list (CONS f fs) x = cvh_apply_list fs (f x))`;;
cvh_fails "trans apply_list fails" (fun () -> cval_trans cvh_apply_list);;

(* Line 350. *)
cval_test "rec_define_from_to prog" (fun () -> cval_define_from_to `:cvh_prog`);;
let cvh_prog_id = define `cvh_prog_id (p:cvh_prog) = p`;;
cval_test "trans prog identity" (fun () -> ignore(cval_trans cvh_prog_id));;
cval_test_eq "eval prog identity"
  (fun () ->
     cval_eval `cvh_prog_id (Cvh_Assign "x" (Cvh_eOp Cvh_Add [Cvh_eConst (-- &1)]))`)
  `cvh_prog_id (Cvh_Assign "x" (Cvh_eOp Cvh_Add [Cvh_eConst (-- &1)])) =
   Cvh_Assign "x" (Cvh_eOp Cvh_Add [Cvh_eConst (-- &1)])`;;

(* Lines 352-363: overlapping clauses. Adapted: HOL Light's define does not
   accept the overlap of nothing t [x] and nothing t (x::xs), so the third
   clause is stated for lists of two or more elements, which is what HOL4's
   first-match reading gives it. *)
let cvh_light_INDUCT, cvh_light_RECURSION = define_type
  "cvh_light = Cvh_Red | Cvh_Yellow | Cvh_Green";;
let cvh_nothing = define
  `(cvh_nothing (t:cvh_light) [] = one) /\
   (cvh_nothing t [x:A] = one) /\
   (cvh_nothing t (CONS x (CONS y xs)) = cvh_nothing Cvh_Red (CONS y xs))`;;
cval_test "trans nothing" (fun () -> ignore(cval_trans cvh_nothing));;

(* Lines 365-412: c_exp nests list at c_exp and at num # c_exp: the accepted
   deficit. Adapted for exp_size_alt: Letrec's (num # c_exp) list, which
   exp_size_alt does not read, becomes (num # num) list. exp_size_alt has no
   clause for Raise, so it has a precondition, and its cv function's
   termination is proved by a tactic given by the user (HOL4: WF_REL_TAC with
   cv_size of either argument, then cv_termination_tac). *)
let cvh_clos_op_INDUCT, cvh_clos_op_RECURSION = define_type
  "cvh_clos_op = Cvh_cAdd | Cvh_cSub";;
let cvh_c_exp_INDUCT, cvh_c_exp_RECURSION = define_type
  "cvh_c_exp = Cvh_cVar num num
             | Cvh_cIf num cvh_c_exp cvh_c_exp cvh_c_exp
             | Cvh_cLet num (cvh_c_exp list) cvh_c_exp
             | Cvh_cRaise num cvh_c_exp
             | Cvh_cHandle num cvh_c_exp cvh_c_exp
             | Cvh_cTick num cvh_c_exp
             | Cvh_cCall num num num (cvh_c_exp list)
             | Cvh_cApp num (num option) cvh_c_exp (cvh_c_exp list)
             | Cvh_cFn string (num option) ((num list) option) num cvh_c_exp
             | Cvh_cLetrec (string list) (num option) ((num list) option)
                           ((num # cvh_c_exp) list) cvh_c_exp
             | Cvh_cOp num cvh_clos_op (cvh_c_exp list)";;
cvh_nested_deficit "c_exp (deficit)" `:cvh_c_exp`;;

let cvh_d_exp_INDUCT, cvh_d_exp_RECURSION = define_type
  "cvh_d_exp = Cvh_dVar num num
             | Cvh_dIf num cvh_d_exp cvh_d_exp cvh_d_exp
             | Cvh_dLet num (cvh_d_exp list) cvh_d_exp
             | Cvh_dRaise num cvh_d_exp
             | Cvh_dHandle num cvh_d_exp cvh_d_exp
             | Cvh_dTick num cvh_d_exp
             | Cvh_dCall num num num (cvh_d_exp list)
             | Cvh_dApp num (num option) cvh_d_exp (cvh_d_exp list)
             | Cvh_dFn string (num option) ((num list) option) num cvh_d_exp
             | Cvh_dLetrec (string list) (num option) ((num list) option)
                           ((num # num) list) cvh_d_exp
             | Cvh_dOp num cvh_clos_op (cvh_d_exp list)";;
let cvh_exp_size_alt = new_recursive_definition cvh_d_exp_RECURSION
  `(cvh_exp_size_alt (Cvh_dVar v w) = 1) /\
   (cvh_exp_size_alt (Cvh_dIf a b c d) =
      1 + cvh_exp_size_alt b + cvh_exp_size_alt c + cvh_exp_size_alt d) /\
   (cvh_exp_size_alt (Cvh_dLet a es e) = 1 + cvh_exp_size_alt e + cvh_exp_sizes_alt es) /\
   (cvh_exp_size_alt (Cvh_dHandle a0 a1 a2) =
      1 + cvh_exp_size_alt a1 + cvh_exp_size_alt a2) /\
   (cvh_exp_size_alt (Cvh_dTick a0 a1) = 1 + cvh_exp_size_alt a1) /\
   (cvh_exp_size_alt (Cvh_dCall c0 c1 c2 c3) = 1 + cvh_exp_sizes_alt c3) /\
   (cvh_exp_size_alt (Cvh_dApp p0 p1 p2 p3) =
      1 + cvh_exp_size_alt p2 + cvh_exp_sizes_alt p3) /\
   (cvh_exp_size_alt (Cvh_dFn f0 f1 f2 f3 f4) = 1 + cvh_exp_size_alt f4) /\
   (cvh_exp_size_alt (Cvh_dLetrec l0 l1 l2 l3 l4) = 6 + cvh_exp_size_alt l4) /\
   (cvh_exp_size_alt (Cvh_dOp o0 o1 o2) = 1 + cvh_exp_sizes_alt o2) /\
   (cvh_exp_sizes_alt [] = 0) /\
   (cvh_exp_sizes_alt (CONS x xs) = cvh_exp_size_alt x + cvh_exp_sizes_alt xs)`;;
let cvh_exp_size_alt_pre = ref TRUTH;;
cval_test "auto_trans_pre_rec exp_size_alt" (fun () ->
  cvh_exp_size_alt_pre :=
    cval_auto_trans_pre_rec "" cvh_exp_size_alt
      (cval_try_measures [`\p:cval#cval. cval_sum_size (SND p)`]));;
let cvh_exp_size_alt_cases () = CONJUNCTS !cvh_exp_size_alt_pre;;
cval_test_guarded "eval exp_size_alt"
  `cvh_exp_size_alt (Cvh_dLet 0 [Cvh_dVar 1 2] (Cvh_dTick 3 (Cvh_dVar 4 5)))`
  `cval_pre_cvh_exp_size_alt (Cvh_dLet 0 [Cvh_dVar 1 2] (Cvh_dTick 3 (Cvh_dVar 4 5)))`
  (cval_test_pre_tac (cvh_exp_size_alt_cases ())
     [distinctness "cvh_d_exp"; injectivity "cvh_d_exp"])
  `cvh_exp_size_alt (Cvh_dLet 0 [Cvh_dVar 1 2] (Cvh_dTick 3 (Cvh_dVar 4 5))) = 4`;;
cval_test_unproved "eval exp_size_alt Raise"
  `cvh_exp_size_alt (Cvh_dRaise 0 (Cvh_dVar 1 2))`
  `cval_pre_cvh_exp_size_alt (Cvh_dRaise 0 (Cvh_dVar 1 2))`
  (ONCE_REWRITE_TAC[hd (cvh_exp_size_alt_cases ())] THEN MESON_TAC[]);;

(* Lines 414-429: a polymorphic constant function. x_exp and dest_handle_If
   are defined in HOL4 but their translation is commented out: not ported. *)
let cvh_can_raise = define `cvh_can_raise (x:A) = T`;;
cval_test "trans can_raise" (fun () -> ignore(cval_trans cvh_can_raise));;

(* Lines 434-438: commented out in HOL4. *)
(* Lines 440-451: str_fmap_test. Excluded: accepted deficit (finite maps). *)
(* Lines 453-456: fCARD. Excluded: accepted deficit (finite sets). *)

(* ------------------------------------------------------------------------- *)
(* Conflicting cv_rep translations and cv_rep_delete (lines 458-481). HOL4's *)
(* cv_inc_thm is the entry cval_fn_cvh_inc; save_thm [cv_rep] is           *)
(* cval_rep_add.                                                             *)
(* ------------------------------------------------------------------------- *)

let cvh_inc_weak () = DISCH `T /\ T` !cvh_inc_thm;;

(* The same theorem under a second name is not a conflict. *)
cval_test "rep add same theorem" (fun () ->
  cval_rep_add "cvh_inc_again" !cvh_inc_thm);;
cval_test_eq "eval inc after same theorem" (fun () -> cval_eval `cvh_inc 3`)
  `cvh_inc 3 = 4`;;

(* A different translation of inc is. *)
cvh_fails "rep add weaker fails" (fun () -> cval_rep_add "cvh_inc_weak" (cvh_inc_weak ()));;

(* After removing both names of the first translation, the second can be
   added and used. *)
cval_test "rep delete inc" (fun () -> cval_rep_delete "cval_fn_cvh_inc");;
cvh_fails "rep add weaker fails again"
  (fun () -> cval_rep_add "cvh_inc_weak" (cvh_inc_weak ()));;
cval_test "rep delete inc again" (fun () -> cval_rep_delete "cvh_inc_again");;
cval_test "rep add weaker" (fun () -> cval_rep_add "cvh_inc_weak2" (cvh_inc_weak ()));;
cvh_fails "rep delete removed name fails" (fun () -> cval_rep_delete "cval_fn_cvh_inc");;
cval_test_eq "eval inc after weaker" (fun () -> cval_eval `cvh_inc 3`)
  `cvh_inc 3 = 4`;;

cvh_fails "rep delete unknown name fails"
  (fun () -> cval_rep_delete "no_such_cv_rep_thm");;

cval_test_summary "hol4_auto_selftest";;
