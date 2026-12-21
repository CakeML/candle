(* Tests of mutually recursive definitions. HOL Light's define takes one
   function; mutual definitions come from a recursion theorem
   (new_recursive_definition) or from new_specification. *)

needs "candle/cval/cval_tests/harness.ml";;

(* HOL4's automation/selftest.sml: even and odd. *)
let cvt_even = new_specification ["cvt_even"; "cvt_odd"]
  (prove(`?ev od. (ev 0 <=> T) /\ (!n. ev (SUC n) <=> od n) /\
                  (od 0 <=> F) /\ (!n. od (SUC n) <=> ev n)`,
         EXISTS_TAC `EVEN` THEN EXISTS_TAC `ODD` THEN
         REWRITE_TAC[EVEN; ODD; NOT_EVEN; NOT_ODD]));;
cval_test "trans even/odd" (fun () -> ignore(cval_trans cvt_even));;
cval_test_eq "eval even" (fun () -> cval_eval `cvt_even 10`) `cvt_even 10 <=> T`;;
cval_test_eq "eval odd" (fun () -> cval_eval `cvt_odd 7`) `cvt_odd 7 <=> T`;;

(* HOL4's xx_yy: recursion through a list of the type. *)
let cvt_xx_INDUCT, cvt_xx_RECURSION = define_type
  "cvt_xx = Cvt_XX cvt_xx | Cvt_YY (cvt_xx list)";;
let cvt_depth = new_recursive_definition cvt_xx_RECURSION
  `(cvt_depth (Cvt_XX x) = cvt_depth x) /\
   (cvt_depth (Cvt_YY xs) = cvt_depth_list xs) /\
   (cvt_depth_list [] = 0) /\
   (cvt_depth_list (CONS y ys) = cvt_depth y + cvt_depth_list ys + 1)`;;
cval_test "trans depth" (fun () -> ignore(cval_trans cvt_depth));;
cval_test_eq "eval depth"
  (fun () -> cval_eval `cvt_depth (Cvt_YY [Cvt_YY []; Cvt_XX (Cvt_YY [])])`)
  `cvt_depth (Cvt_YY [Cvt_YY []; Cvt_XX (Cvt_YY [])]) = 2`;;

(* Different arities. *)
let cvt_sz = new_recursive_definition cvt_xx_RECURSION
  `(cvt_sz k (Cvt_XX x) = cvt_sz k x + k) /\
   (cvt_sz k (Cvt_YY xs) = cvt_szl xs) /\
   (cvt_szl [] = 1) /\
   (cvt_szl (CONS y ys) = cvt_sz 2 y + cvt_szl ys)`;;
cval_test "trans sz" (fun () -> ignore(cval_trans cvt_sz));;
cval_test_eq "eval sz"
  (fun () -> cval_eval `cvt_sz 5 (Cvt_XX (Cvt_YY [Cvt_XX (Cvt_YY [])]))`)
  `cvt_sz 5 (Cvt_XX (Cvt_YY [Cvt_XX (Cvt_YY [])])) = 9`;;

(* The compute code is the cv functions' own equations: cval_fn_cvt_sz calls
   cval_fn_cvt_szl directly, not through the merged function. *)
cval_test "direct compute equations" (fun () ->
  let eq = assoc "cval_fn_cvt_sz" !cval_code_db in
  let cs = map (fst o dest_const) (find_terms is_const (rhs(concl eq))) in
  if mem "cval_mfn_cvt_sz_cvt_szl" cs || not (mem "cval_fn_cvt_szl" cs)
  then failwith (string_of_thm eq));;

(* A selector other than Cexp_num 0 selects the last function (cvt_szl, at
   Cexp_num 1), in the merged function's dispatch and in every measure. *)
cval_test "malformed selector: dispatch" (fun () ->
  let spec = snd(find (fun ((ns,_),_) -> ns = ["cval_mfn_cvt_sz_cvt_szl"])
                      !the_specifications) in
  let tac = REPEAT GEN_TAC THEN GEN_REWRITE_TAC BINOP_CONV [spec] THEN
            REWRITE_TAC[cexp_eq_def; CVAL_INJ; CVAL_DISTINCT; CVAL_C2B;
                        CVAL_C2B_B2C] THEN
            CONV_TAC NUM_REDUCE_CONV in
  ignore(prove(`!a b. cval_mfn_cvt_sz_cvt_szl (Cexp_num 5) a b =
                      cval_mfn_cvt_sz_cvt_szl (Cexp_num 1) a b`, tac));
  ignore(prove(`!a b. cval_mfn_cvt_sz_cvt_szl (Cexp_pair a a) a b =
                      cval_mfn_cvt_sz_cvt_szl (Cexp_num 1) a b`, tac)));;
cval_test "malformed selector: measures" (fun () ->
  let a = `a:cval` and b = `b:cval` in
  let arg sel = mk_pair(sel, mk_pair(a, b)) in
  do_list (fun m ->
    do_list (fun sel ->
      ignore(prove(mk_eq(mk_comb(m, arg sel), mk_comb(m, arg `Cexp_num 1`)),
        CONV_TAC(DEPTH_CONV BETA_CONV) THEN
        REWRITE_TAC[FST; SND; CVAL_INJ; CVAL_DISTINCT] THEN
        CONV_TAC NUM_REDUCE_CONV)))
      [`Cexp_num 5`; `Cexp_pair a a`])
    (cval_measures_mutual [2; 1]));;

(* Conditional equations in a mutual definition (HOL4's preprocess_def):
   each guard joins its own function's precondition. *)
let cvt_gev = new_specification ["cvt_gev"; "cvt_god"]
  (prove(`?ev od. (!n. n < 50 ==> (ev n <=> if n = 0 then T else od (n - 1))) /\
                  (!n. ~(n = 7) ==> (od n <=> if n = 0 then F else ev (n - 1)))`,
         EXISTS_TAC `EVEN` THEN EXISTS_TAC `ODD` THEN CONJ_TAC THEN
         INDUCT_TAC THEN
         REWRITE_TAC[EVEN; ODD; NOT_SUC; SUC_SUB1; NOT_EVEN; NOT_ODD]));;
cval_test "trans gev/god not total" (fun () ->
  if can cval_trans cvt_gev then failwith "translated as total");;
let cvt_gev_pre = ref TRUTH;;
cval_test "trans_pre gev/god" (fun () -> cvt_gev_pre := cval_trans_pre "" cvt_gev);;
cval_test "gev/god guards in their own preconditions" (fun () ->
  let has p th = can (find_term p) (concl th) in
  let lt50 t = is_comb t && is_comb(rator t) &&
               rator(rator t) = `(<):num->num->bool` && rand t = `50`
  and is7 t = is_eq t && rand t = `7` in
  match CONJUNCTS !cvt_gev_pre with
    [c1; c2] when has lt50 c1 && not (has is7 c1) &&
                  has is7 c2 && not (has lt50 c2) -> ()
  | _ -> failwith (string_of_thm !cvt_gev_pre));;
cval_test_guarded "eval gev" `cvt_gev 4` `cval_pre_cvt_gev 4`
  (cval_test_pre_tac [!cvt_gev_pre] []) `cvt_gev 4 <=> T`;;
cval_test_unproved "eval god 7" `cvt_god 7` `cval_pre_cvt_god 7`
  (ONCE_REWRITE_TAC[!cvt_gev_pre] THEN REWRITE_TAC[]);;

cval_test_summary "mutual";;
