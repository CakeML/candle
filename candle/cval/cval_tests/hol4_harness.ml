(* Helpers for the ports of HOL4's cv tests                                  *)
(* (candle/cval/cval_tests/hol4_*.ml).                                       *)

needs "candle/cval/cval_tests/harness.ml";;

(* s contains k. *)
let cvh_contains k s =
  let n = String.length k in
  let rec has i = i + n <= String.length s &&
                  (String.sub s i n = k || has (i + 1)) in
  has 0;;

(* f () must fail (HOL4's test_for_failure). *)
let cvh_fails name f =
  cval_test name (fun () ->
    let ok = try ignore(f ()); true with _ -> false in
    if ok then failwith "unexpected success");;

(* f () must fail with a message containing k. *)
let cvh_fails_with name k f =
  cval_test name (fun () ->
    let msg = try ignore(f ()); None with Failure s -> Some s in
    match msg with
      None -> failwith "unexpected success"
    | Some s -> if not (cvh_contains k s) then failwith s);;

(* cval_define_from_to rejects ty as a datatype family nesting one type
   operator at two types, which new_recursive_definition does not support. *)
let cvh_nested_deficit name ty =
  cvh_fails_with name "nests a type operator at two types"
    (fun () -> cval_define_from_to ty);;

(* A termination tactic for a function over :cval: the measure m, then case
   analysis on every :cval variable and arithmetic. *)
let cvh_wf_tac m =
  EXISTS_TAC (mk_icomb(`MEASURE:(A->num)->A->A->bool`, m)) THEN
  REWRITE_TAC[WF_MEASURE; MEASURE; FORALL_PAIR_THM; FST; SND] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  W(fun (_,w) -> MAP_EVERY (fun v -> STRUCT_CASES_TAC(SPEC v CVAL_CASES))
                   (filter (fun v -> type_of v = `:cval`) (frees w))) THEN
  REWRITE_TAC[cexp_add_def; cexp_sub_def; cexp_mul_def; cexp_div_def;
              cexp_mod_def; cexp_less_def; cexp_eq_def; cexp_ispair_def;
              cexp_fst_def; cexp_snd_def; CVAL_C2B; CVAL_INJ; CVAL_DISTINCT;
              cval_sum_size_def; NOT_SUC] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[NOT_SUC] THEN ASM_ARITH_TAC;;
