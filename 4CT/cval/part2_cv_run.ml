(* ========================================================================= *)
(* 4CT/cval/part2_cv_run.ml                                                  *)
(*                                                                           *)
(* Part 2 by the cv translation of part2_cv.ml: p2cv_run_indices records the *)
(* theorems |- check_reducible cfNNN <=> T in p2cv_results, as part2_run.ml  *)
(* does for the eval_compile path.                                           *)
(* ========================================================================= *)

needs "4CT/cval/part2_cv_pre.ml";;
needs "4CT/part2_config_list.ml";;
needs "4CT/cfreducible.ml";;

let p2cv_results = ref ([] : (int * thm) list);;

(* Proves the precondition cval_pre_check_reducible cf that cval_eval leaves *)
(* on a configuration, from cubic_prog (cfprog cf), itself evaluated.        *)
let p2cv_discharge : (term -> thm) ref =
  ref (fun p ->
    let cf = rand p in
    let inv = cval_eval (mk_comb(`cubic_prog`, mk_comb(`cfprog`, cf))) in
    MP (SPEC cf P2CV_PRE_CHECK_REDUCIBLE) (EQT_ELIM inv));;

let p2cv_check i =
  let cf_thm = assoc i p2_config_thms in
  let th0 = cval_eval (mk_comb(`check_reducible`, rand(concl cf_thm))) in
  let th1 = if is_imp(concl th0)
            then MP th0 (!p2cv_discharge (fst(dest_imp(concl th0))))
            else th0 in
  let th = TRANS (AP_TERM `check_reducible` cf_thm) th1 in
  if hyp th <> [] || rand(concl th) <> `T` then
    failwith ("p2cv_check: cf" ^ string_of_int i ^ " gave " ^ string_of_thm th)
  else th;;

let p2cv_run_indices idxs =
  List.iter (fun i ->
    let th = p2cv_check i in
    p2cv_results := (i, th) :: !p2cv_results;
    Printf.printf "P2: cf%03d %s\n%!" i (string_of_term (concl th)))
    idxs;
  Printf.printf "===P2CV_RUN_DONE: %d configs===\n%!" (length idxs);;
