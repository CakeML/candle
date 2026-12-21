(* HOL4's examples/cv_compute/finite_fun_exampleScript.sml: a user-supplied
   encoding of a function type (a memory), translations of its operations
   given as rep theorems, and the translation and evaluation of a function
   that uses them.

   Adapted. HOL4's memory is :256 word -> num, encoded as an sptree of its
   nonzero values; sptree has no counterpart in HOL Light. The
   memory here is :bool -> num, encoded as the pair of its two values; the
   mechanism tested is the same: [cv_from_to] (cval_from_to_add), [cv_rep]
   (cval_rep_add) and cv functions defined by hand (cval_define,
   cval_code_add). HOL4's lemmas about sptree (wf_build_spt, lookup_build_spt_*,
   to_mem_eq) have no counterpart. HOL Light has no function update
   operator (HOL4's =+): mem_update is defined directly. *)

needs "candle/cval/cval_tests/harness.ml";;
needs "candle/cval/cval_tests/hol4_harness.ml";;

(* Lines 12-30: the encoding. *)
let cvh_from_mem = new_definition
  `cvh_from_mem (m:bool->num) = Cexp_pair (Cexp_num (m F)) (Cexp_num (m T))`;;
let cvh_to_mem = new_definition
  `cvh_to_mem v = \a:bool. if a then cval_c2n (Cexp_snd v) else cval_c2n (Cexp_fst v)`;;

(* Lines 72-85: [cv_from_to]. *)
let cvh_from_to_mem = prove
 (`cval_from_to cvh_from_mem cvh_to_mem`,
  REWRITE_TAC[cval_from_to_def; cvh_from_mem; cvh_to_mem; cexp_fst_def;
              cexp_snd_def; cval_c2n_def; FUN_EQ_THM] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;
cval_test "from_to mem" (fun () -> cval_from_to_add "cvh_from_to_mem" cvh_from_to_mem);;
(* HOL4's EVAL has every definition, to_mem_def among them; here the decoder
   is registered for decoding. *)
cval_test "to mem" (fun () -> cval_to_add [cvh_to_mem]);;

(* Lines 87-110: the operations and their cv functions. *)
let cvh_mem_lookup = new_definition `cvh_mem_lookup a (m:bool->num) = m a`;;
let cvh_mem_update = new_definition
  `cvh_mem_update a v (m:bool->num) = \x. if x = a then v else m x`;;
let cvh_mem_empty = new_definition `cvh_mem_empty = (\a:bool. 0)`;;

let cvh_cv_mem_lookup = cval_define "cvh_cv_mem_lookup"
  `cvh_cv_mem_lookup a m = Cexp_if a (Cexp_snd m) (Cexp_fst m)` None;;
let cvh_cv_mem_update = cval_define "cvh_cv_mem_update"
  `cvh_cv_mem_update a v m =
     Cexp_if a (Cexp_pair (Cexp_fst m) v) (Cexp_pair v (Cexp_snd m))` None;;
cval_code_add cvh_cv_mem_lookup;;
cval_code_add cvh_cv_mem_update;;

(* Lines 112-156: [cv_rep]. *)
let cvh_mem_rep_tac =
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cvh_from_mem; cvh_mem_empty; cvh_mem_lookup; cvh_mem_update;
              cvh_cv_mem_lookup; cvh_cv_mem_update] THEN
  TRY(BOOL_CASES_TAC `a:bool`) THEN
  REWRITE_TAC[cval_b2c_def; cexp_if_def; cexp_fst_def; cexp_snd_def];;
let cvh_mem_empty_rep = prove
 (`cvh_from_mem cvh_mem_empty = Cexp_pair (Cexp_num 0) (Cexp_num 0)`,
  cvh_mem_rep_tac);;
let cvh_mem_lookup_rep = prove
 (`!a m. Cexp_num (cvh_mem_lookup a m) =
         cvh_cv_mem_lookup (cval_b2c a) (cvh_from_mem m)`,
  cvh_mem_rep_tac);;
let cvh_mem_update_rep = prove
 (`!a v m. cvh_from_mem (cvh_mem_update a v m) =
           cvh_cv_mem_update (cval_b2c a) (Cexp_num v) (cvh_from_mem m)`,
  cvh_mem_rep_tac);;
cval_test "rep mem_empty" (fun () -> cval_rep_add "cvh_mem_empty_rep" cvh_mem_empty_rep);;
cval_test "rep mem_lookup" (fun () -> cval_rep_add "cvh_mem_lookup_rep" cvh_mem_lookup_rep);;
cval_test "rep mem_update" (fun () -> cval_rep_add "cvh_mem_update_rep" cvh_mem_update_rep);;

(* Lines 163-173: a function on memories, translated. HOL4 rewrites its
   definition into the operations with to_mem_funs (lines 158-159); here it
   is stated with them (HOL4's address 60w is T). *)
let cvh_mem_test = new_definition
  `cvh_mem_test (mem1:bool->num) mem2 a =
     if cvh_mem_lookup a mem1 + cvh_mem_lookup a mem2 < 100 then
       cvh_mem_update T 45 (cvh_mem_update a (cvh_mem_lookup a mem1 + 1) mem2)
     else cvh_mem_empty`;;
cval_test "trans mem_test" (fun () -> ignore(cval_trans cvh_mem_test));;

(* Line 175. *)
cval_test "eval mem_test" (fun () ->
  let tm = `cvh_mem_test cvh_mem_empty cvh_mem_empty F` in
  let th = cval_eval tm in
  if hyp th <> [] || not (is_eq(concl th)) || lhs(concl th) <> tm
  then failwith (string_of_thm th);
  let at a = rhs(concl(cval_to_eval_conv (mk_comb(rhs(concl th), a)))) in
  if at `F` <> `1` || at `T` <> `45` then failwith (string_of_thm th));;
cval_test "eval_raw mem_test" (fun () ->
  let tm = `cvh_mem_test cvh_mem_empty cvh_mem_empty F` in
  let th = cval_eval_raw tm in
  if hyp th <> [] || concl th <>
     `cvh_mem_test cvh_mem_empty cvh_mem_empty F =
      cvh_to_mem (Cexp_pair (Cexp_num 1) (Cexp_num 45))`
  then failwith (string_of_thm th));;

cval_test_summary "hol4_finite_fun";;
