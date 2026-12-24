(* The checks of candle/cval/cval_tests/*.ml: each prints "CVAL-TEST ok <name>"
   or "CVAL-TEST FAIL <name>: <reason>" and goes on; cval_test_summary
   prints the failed names. cval_test_count and cval_test_failed_all count
   over all files loaded in the session (check.ml). *)

needs "candle/cval/cval.ml";;

let cval_test_failures = ref ([] : string list);;

let cval_test_count = ref 0;;

let cval_test_failed_all = ref ([] : string list);;

let cval_test name f =
  incr cval_test_count;
  try f (); print_string ("CVAL-TEST ok " ^ name ^ "\n")
  with Failure s ->
         cval_test_failures := name :: !cval_test_failures;
         print_string ("CVAL-TEST FAIL " ^ name ^ ": " ^ s ^ "\n")
     | Cval_needs_translation(_, t) ->
         cval_test_failures := name :: !cval_test_failures;
         print_string ("CVAL-TEST FAIL " ^ name ^ ": no translation of " ^
                       string_of_term t ^ "\n")
     | e ->
         cval_test_failures := name :: !cval_test_failures;
         print_string ("CVAL-TEST FAIL " ^ name ^ ": exception\n");;

(* th has no hypotheses and its conclusion is tm, up to alpha. *)
let cval_test_eq name th tm =
  cval_test name (fun () ->
    let th = th () in
    if not (aconv (concl th) tm) || hyp th <> [] then
      failwith ("got " ^ string_of_thm th));;

(* cval_eval tm is |- pre ==> tm = v, without hypotheses, for exactly pre. *)
let cval_test_antecedent tm pre =
  let th = cval_eval tm in
  let c = concl th in
  if hyp th <> [] || not (is_imp c) || not (aconv (fst(dest_imp c)) pre) ||
     not (is_eq(snd(dest_imp c))) || not (aconv (lhs(snd(dest_imp c))) tm)
  then failwith ("got " ^ string_of_thm th) else th;;

(* tm outside its domain: the antecedent is pre, and tac proves ~pre. *)
let cval_test_unproved name tm pre tac =
  cval_test name (fun () ->
    ignore(cval_test_antecedent tm pre);
    ignore(prove(mk_neg pre, tac)));;

(* tm inside its domain: the antecedent is pre, tac proves it, and the
   result is r. *)
let cval_test_guarded name tm pre tac r =
  cval_test name (fun () ->
    let th = MP (cval_test_antecedent tm pre) (prove(pre, tac)) in
    if not (aconv (concl th) r) then failwith ("got " ^ string_of_thm th));;

(* Proves a closed instance of a precondition by unfolding its cases
   theorems until no application remains; facts are the constructor facts
   of the argument types beyond lists. *)
let cval_test_pre_tac cases facts =
  REPEAT(CHANGED_TAC(ONCE_REWRITE_TAC cases THEN
    REWRITE_TAC([NOT_CONS_NIL; CONS_11; IMP_CONJ; RIGHT_FORALL_IMP_THM;
                 FORALL_UNWIND_THM1; FORALL_UNWIND_THM2] @ facts) THEN
    CONV_TAC NUM_REDUCE_CONV));;

(* As cval_test_guarded, pre discharged by evaluating it with cval_eval. *)
let cval_test_by_eval name tm pre r =
  cval_test name (fun () ->
    let th = MP (cval_test_antecedent tm pre) (EQT_ELIM (cval_eval pre)) in
    if not (aconv (concl th) r) then failwith ("got " ^ string_of_thm th));;

(* The literal of tm, found by encoding tm with rewriting, is accepted by
   cval_literal, with a theorem about that literal. *)
let cval_test_literal name tm =
  cval_test name (fun () ->
    let ty = type_of tm in
    let enc = cval_from_eval_conv () (mk_comb(cval_from_for ty, tm)) in
    let v = rand(concl enc) in
    let th = cval_literal ty v in
    let r = mk_eq(mk_comb(cval_from_for ty, mk_comb(cval_to_for ty, v)), v) in
    if hyp th <> [] || concl th <> r then failwith (string_of_thm th));;

let cval_test_not_literal name ty v =
  cval_test name (fun () ->
    match (try Some(cval_literal ty v) with Failure _ -> None) with
      Some th -> failwith ("accepted: " ^ string_of_thm th)
    | None -> ());;

let cval_test_summary file =
  print_string ("CVAL-TEST " ^ file ^ " failed: [" ^
                String.concat "; " (rev !cval_test_failures) ^ "]\n");
  cval_test_failed_all :=
    !cval_test_failed_all @
    map (fun n -> file ^ ": " ^ n) (rev !cval_test_failures);
  cval_test_failures := [];;
