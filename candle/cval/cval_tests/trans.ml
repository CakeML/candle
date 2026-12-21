(* Tests of translation, datatypes and the one-line form. *)

needs "candle/cval/cval_tests/harness.ml";;

(* Non-recursive and recursive definitions; evaluation. *)
let cvt_add3 = define `cvt_add3 x y z = x + y * z`;;
cval_test "trans add3" (fun () -> ignore(cval_trans cvt_add3));;
cval_test_eq "eval add3" (fun () -> cval_eval `cvt_add3 1 2 3`)
  `cvt_add3 1 2 3 = 7`;;

let cvt_sum = define `cvt_sum n = if n = 0 then 0 else n + cvt_sum (n - 1)`;;
cval_test "trans sum" (fun () -> ignore(cval_trans cvt_sum));;
cval_test_eq "eval sum" (fun () -> cval_eval `cvt_sum 100`) `cvt_sum 100 = 5050`;;

(* Definitions by patterns. *)
let cvt_len = define
  `(cvt_len [] = 0) /\ (cvt_len (CONS (h:A) t) = 1 + cvt_len t)`;;
cval_test "oneline len" (fun () -> ignore(cval_oneline cvt_len));;
cval_test "trans len" (fun () -> ignore(cval_trans cvt_len));;
cval_test_eq "eval len" (fun () -> cval_eval `cvt_len [1;2;3;4]`)
  `cvt_len [1;2;3;4] = 4`;;

let cvt_fib = define
  `(cvt_fib 0 = 0) /\ (cvt_fib 1 = 1) /\
   (cvt_fib (n + 2) = cvt_fib n + cvt_fib (n + 1))`;;
cval_test "trans fib" (fun () -> ignore(cval_trans cvt_fib));;
cval_test_eq "eval fib" (fun () -> cval_eval `cvt_fib 20`) `cvt_fib 20 = 6765`;;

(* A datatype, its encoding defined on demand. *)
let cvt_col_INDUCT, cvt_col_RECURSION = define_type
  "cvt_col = Cvt_c0 | Cvt_c1 | Cvt_c2 | Cvt_c3";;
(* Clauses that leave cases uncovered: a precondition. *)
let cvt_addc = define
  `(cvt_addc Cvt_c0 x = x) /\ (cvt_addc Cvt_c1 Cvt_c0 = Cvt_c1) /\
   (cvt_addc Cvt_c1 Cvt_c1 = Cvt_c0) /\ (cvt_addc Cvt_c2 z = Cvt_c3)`;;
let cvt_addc_pre = ref TRUTH;;
cval_test "trans_pre addc" (fun () -> cvt_addc_pre := cval_trans_pre "" cvt_addc);;
cval_test_guarded "eval addc" `cvt_addc Cvt_c1 Cvt_c1`
  `cval_pre_cvt_addc Cvt_c1 Cvt_c1`
  (REWRITE_TAC[!cvt_addc_pre; distinctness "cvt_col"])
  `cvt_addc Cvt_c1 Cvt_c1 = Cvt_c0`;;

let cvt_tree_INDUCT, cvt_tree_RECURSION = define_type
  "cvt_tree = Cvt_leaf | Cvt_node cvt_tree num cvt_tree";;
let cvt_tsum = define
  `(cvt_tsum Cvt_leaf = 0) /\
   (cvt_tsum (Cvt_node l n r) = cvt_tsum l + n + cvt_tsum r)`;;
cval_test "trans tsum" (fun () -> ignore(cval_trans cvt_tsum));;
cval_test_eq "eval tsum"
  (fun () -> cval_eval `cvt_tsum (Cvt_node (Cvt_node Cvt_leaf 1 Cvt_leaf) 2 Cvt_leaf)`)
  `cvt_tsum (Cvt_node (Cvt_node Cvt_leaf 1 Cvt_leaf) 2 Cvt_leaf) = 3`;;

(* A result of a datatype, decoded. *)
let cvt_mirror = define
  `(cvt_mirror Cvt_leaf = Cvt_leaf) /\
   (cvt_mirror (Cvt_node l n r) = Cvt_node (cvt_mirror r) n (cvt_mirror l))`;;
cval_test "trans mirror" (fun () -> ignore(cval_trans cvt_mirror));;
cval_test_eq "eval mirror"
  (fun () -> cval_eval `cvt_mirror (Cvt_node (Cvt_node Cvt_leaf 1 Cvt_leaf) 2 Cvt_leaf)`)
  `cvt_mirror (Cvt_node (Cvt_node Cvt_leaf 1 Cvt_leaf) 2 Cvt_leaf) =
   Cvt_node Cvt_leaf 2 (Cvt_node Cvt_leaf 1 Cvt_leaf)`;;

(* A partial function: a precondition. *)
let cvt_hd = define `cvt_hd (CONS (h:num) t) = h`;;
let cvt_hd_pre = ref TRUTH;;
cval_test "trans_pre hd" (fun () -> cvt_hd_pre := cval_trans_pre "" cvt_hd);;
cval_test_guarded "eval hd" `cvt_hd [5;6]` `cval_pre_cvt_hd [5;6]`
  (REWRITE_TAC[!cvt_hd_pre; NOT_CONS_NIL]) `cvt_hd [5;6] = 5`;;

(* A recursive precondition. *)
let cvt_lastn = define
  `(cvt_lastn [x:num] = x) /\
   (cvt_lastn (CONS x (CONS y t)) = cvt_lastn (CONS y t))`;;
let cvt_lastn_pre = ref TRUTH;;
cval_test "trans_pre lastn" (fun () -> cvt_lastn_pre := cval_trans_pre "" cvt_lastn);;
(* The result is the cases theorem !v. cval_pre_cvt_lastn v <=> .., over the *)
(* definition's argument name. *)
cval_test "lastn cases theorem" (fun () ->
  let vs, b = strip_forall(concl !cvt_lastn_pre) in
  let l = lhand b in
  if not (is_iff b) || vs = [] || l <> mk_comb(`cval_pre_cvt_lastn`, hd vs)
  then failwith (string_of_thm !cvt_lastn_pre));;
cval_test_guarded "eval lastn" `cvt_lastn [5;6;7]` `cval_pre_cvt_lastn [5;6;7]`
  (cval_test_pre_tac [!cvt_lastn_pre] [])
  `cvt_lastn [5;6;7] = 7`;;
cval_test_unproved "eval lastn []" `cvt_lastn []` `cval_pre_cvt_lastn []`
  (ONCE_REWRITE_TAC[!cvt_lastn_pre] THEN REWRITE_TAC[]);;

(* A failed total translation defines no precondition; then cval_trans_pre  *)
(* under a name of the user's in the same session.                           *)
let cvt_lastm = define
  `(cvt_lastm [x:num] = x) /\
   (cvt_lastm (CONS x (CONS y t)) = cvt_lastm (CONS y t))`;;
cval_test "trans lastm fails" (fun () ->
  if can cval_trans cvt_lastm then failwith "translated as total";
  if can get_const_type "cval_pre_cvt_lastm" then
    failwith "the failed total attempt defined a precondition");;
let cvt_lastm_pre = ref TRUTH;;
cval_test "trans_pre lastm named, after failure" (fun () ->
  cvt_lastm_pre := cval_trans_pre "cvt_lastm_pre" cvt_lastm;
  ignore(get_const_type "cvt_lastm_pre"));;
cval_test_guarded "eval lastm" `cvt_lastm [5;6]` `cvt_lastm_pre [5;6]`
  (cval_test_pre_tac [!cvt_lastm_pre] [])
  `cvt_lastm [5;6] = 6`;;

(* A total recursive function: the precondition is proved total over a      *)
(* predicate variable and no constant is defined, so the default name may    *)
(* be taken; cval_trans_pre then needs another name.                         *)
let cval_pre_cvt_occ = new_definition `cval_pre_cvt_occ = T`;;
let cvt_occ = define
  `(cvt_occ [] = 0) /\ (cvt_occ (CONS (x:num) t) = x + cvt_occ t)`;;
cval_test "trans occ, default precondition name taken" (fun () ->
  ignore(cval_trans cvt_occ));;
cval_test_eq "eval occ" (fun () -> cval_eval `cvt_occ [1;2;3]`)
  `cvt_occ [1;2;3] = 6`;;
let cvt_occp = define
  `(cvt_occp [x:num] = x) /\ (cvt_occp (CONS x (CONS y t)) = cvt_occp (CONS y t))`;;
let cval_pre_cvt_occp = new_definition `cval_pre_cvt_occp = T`;;
cval_test "trans_pre occp, default name taken" (fun () ->
  if can (cval_trans_pre "") cvt_occp then failwith "unexpected success");;
cval_test "trans_pre occp named" (fun () ->
  ignore(cval_trans_pre "cvt_occp_pre" cvt_occp));;

(* The compute equations of a cv term: only cv-typed constants beyond the   *)
(* primitives, LET and numerals (HOL4's get_cv_consts). *)
cval_test "eqs_for rejects a non-cv constant" (fun () ->
  if can cval_eqs_for `Cexp_num (2 + 3)` then failwith "accepted");;
cval_test "eqs_for accepts let and numerals" (fun () ->
  if cval_eqs_for `let x = Cexp_num 1 in Cexp_add x (Cexp_num 2)` <> []
  then failwith "equations found");;

(* gcd (tupled in HOL Light). *)
let cvt_gcd = define `cvt_gcd a b = gcd(a + 1, b)`;;
cval_test "trans gcd" (fun () -> ignore(cval_trans cvt_gcd));;
cval_test_eq "eval gcd" (fun () -> cval_eval `cvt_gcd 11 18`)
  `cvt_gcd 11 18 = 6`;;
cval_test_eq "eval gcd 0" (fun () -> cval_eval `cvt_gcd 4 0`)
  `cvt_gcd 4 0 = 5`;;

(* Parallel let: the second definiens mentions the outer x, not the bound   *)
(* one, so the bound x is renamed when the lets are nested.                 *)
let cvt_plet = define
 `cvt_plet x y = let x = y + 1 and z = x * 10 in x + z`;;
cval_test "trans parallel let" (fun () -> ignore(cval_trans cvt_plet));;
cval_test_eq "eval parallel let" (fun () -> cval_eval `cvt_plet 2 5`)
  `cvt_plet 2 5 = 26`;;
let cvt_plet3 = define
 `cvt_plet3 a = let x = a + 1 and y = a + 2 and z = a + 3 in x * y * z`;;
cval_test "trans parallel let, three binders" (fun () ->
  ignore(cval_trans cvt_plet3));;
cval_test_eq "eval parallel let, three binders"
  (fun () -> cval_eval `cvt_plet3 1`) `cvt_plet3 1 = 24`;;

(* A guarded equation of a constant: the guard joins the precondition (HOL4's *)
(* trans_each), so the total route declines it.                               *)
let cvt_gk_def = new_definition `cvt_gk = 0`;;
let cvt_gk = prove(`F ==> cvt_gk = 1`, REWRITE_TAC[]);;
cval_test "guarded constant: not total" (fun () ->
  let k = "cval_trans: precondition generated" in
  match (try ignore(cval_trans cvt_gk); None with Failure m -> Some m) with
    None -> failwith "translated as total"
  | Some m -> if String.length m < String.length k ||
                 String.sub m 0 (String.length k) <> k then failwith m);;
let cvt_gk_pre = ref TRUTH;;
cval_test "guarded constant: precondition F" (fun () ->
  cvt_gk_pre := cval_trans_pre "" cvt_gk;
  if not (aconv (concl !cvt_gk_pre) `cval_pre_cvt_gk <=> F`)
  then failwith ("got " ^ string_of_thm !cvt_gk_pre));;
cval_test_unproved "guarded constant: eval" `cvt_gk` `cval_pre_cvt_gk`
  (REWRITE_TAC[!cvt_gk_pre]);;
let cvt_gf_def = define `cvt_gf (x:num) = x`;;
let cvt_gf = prove(`!x. F ==> cvt_gf x = x + 1`, REWRITE_TAC[]);;
let cvt_gf_pre = ref TRUTH;;
cval_test "guarded function: precondition F" (fun () ->
  cvt_gf_pre := cval_trans_pre "" cvt_gf;
  if not (aconv (concl !cvt_gf_pre) `!x. cval_pre_cvt_gf x <=> F`)
  then failwith ("got " ^ string_of_thm !cvt_gf_pre));;
cval_test_unproved "guarded function: eval" `cvt_gf 2` `cval_pre_cvt_gf 2`
  (REWRITE_TAC[!cvt_gf_pre]);;

(* A callee without a translation: cval_trans fails naming it (HOL4's        *)
(* cv_trans_no_loop).                                                         *)
let cvt_nd1 = define `cvt_nd1 n = n + 1`;;
let cvt_nd2 = define `cvt_nd2 n = cvt_nd1 n * 2`;;
cval_test "untranslated callee named" (fun () ->
  try ignore(cval_trans cvt_nd2); failwith "translated"
  with Failure s ->
    if s <> "Unable to translate cvt_nd1" then failwith ("got " ^ s));;

(* A recursive equation whose arguments are distinct variables of one name:  *)
(* the assumption for the recursive call keeps them apart.                   *)
let cvt_samename = define
 `cvt_samename n (b:bool) = if n = 0 then b else cvt_samename (n - 1) b`;;
let cvt_samename_x =
  INST [`x:num`,`n:num`; `x:bool`,`b:bool`] (SPEC_ALL cvt_samename);;
cval_test "same-named arguments: recursive assumption" (fun () ->
  let _, (_, th) = cval_mk_assum (concl cvt_samename_x) in
  let cvs = filter (fun v -> type_of v = `:cval`) (frees (concl th)) in
  if length (setify cvs) <> 2 then
    failwith ("cval variables: " ^ String.concat ", " (map string_of_term cvs)));;
cval_test "same-named arguments: trans" (fun () ->
  ignore(cval_trans cvt_samename_x));;
cval_test_eq "same-named arguments: eval" (fun () -> cval_eval `cvt_samename 2 T`)
  `cvt_samename 2 T <=> T`;;

cval_test_summary "trans";;
