(* HOL4's examples/cv_compute/cv_golScript.sml: symbolic game-of-life
   evaluation over boolean expressions. *)

needs "candle/cval/cval_tests/harness.ml";;
needs "candle/cval/cval_tests/hol4_harness.ml";;

(* cval_eval tm proves tm = v without hypotheses. *)
let cvh_evaluates name tm =
  cval_test name (fun () ->
    let th = cval_eval tm in
    if hyp th <> [] || not (is_eq(concl th)) || lhs(concl th) <> tm
    then failwith (string_of_thm th));;

(* Lines 10-23. *)
let cvh_var_INDUCT, cvh_var_RECURSION = define_type
  "cvh_var = Cvh_gA num | Cvh_gB num";;
let cvh_bexp_INDUCT, cvh_bexp_RECURSION = define_type
  "cvh_bexp = Cvh_False | Cvh_True | Cvh_Var cvh_var | Cvh_Not cvh_bexp
            | Cvh_Or cvh_bexp cvh_bexp | Cvh_And cvh_bexp cvh_bexp
            | Cvh_If cvh_var cvh_bexp cvh_bexp";;

(* Lines 25-50: to_bool and the lemma to_bool_SmartIf, on the HOL
   definitions. *)
let cvh_to_bool = define
  `(cvh_to_bool e Cvh_True <=> T) /\
   (cvh_to_bool e Cvh_False <=> F) /\
   (cvh_to_bool e (Cvh_Var v) <=> e v) /\
   (cvh_to_bool e (Cvh_Not x) <=> ~cvh_to_bool e x) /\
   (cvh_to_bool e (Cvh_Or x y) <=> cvh_to_bool e x \/ cvh_to_bool e y) /\
   (cvh_to_bool e (Cvh_And x y) <=> cvh_to_bool e x /\ cvh_to_bool e y) /\
   (cvh_to_bool e (Cvh_If v x y) <=>
      if e v then cvh_to_bool e x else cvh_to_bool e y)`;;
let cvh_smartif = define
  `cvh_smartif v x y =
     if x = Cvh_True /\ y = Cvh_False then Cvh_Var v else
     if x = Cvh_False /\ y = Cvh_True then Cvh_Not (Cvh_Var v) else
     if x = y then x else
     if x = Cvh_True then Cvh_Or (Cvh_Var v) y else
     if y = Cvh_False then Cvh_And (Cvh_Var v) x else
     if x = Cvh_False then Cvh_And (Cvh_Not (Cvh_Var v)) y else
     if y = Cvh_True then Cvh_Or (Cvh_Not (Cvh_Var v)) x else Cvh_If v x y`;;
cval_test "to_bool_SmartIf" (fun () ->
  ignore(prove(`!e v x y. cvh_to_bool e (cvh_smartif v x y) <=>
                          cvh_to_bool e (Cvh_If v x y)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[cvh_smartif] THEN
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[cvh_to_bool; COND_ID] THEN
    ASM_CASES_TAC `(e:cvh_var->bool) v` THEN ASM_REWRITE_TAC[])));;

(* Lines 52-64: FOLDR is HOL Light's ITLIST. *)
let cvh_all_vars = define
  `(cvh_all_vars Cvh_True acc = acc) /\
   (cvh_all_vars Cvh_False acc = acc) /\
   (cvh_all_vars (Cvh_Var v) acc = if MEM v acc then acc else CONS v acc) /\
   (cvh_all_vars (Cvh_Not x) acc = cvh_all_vars x acc) /\
   (cvh_all_vars (Cvh_Or x y) acc = cvh_all_vars x (cvh_all_vars y acc)) /\
   (cvh_all_vars (Cvh_And x y) acc = cvh_all_vars x (cvh_all_vars y acc)) /\
   (cvh_all_vars (Cvh_If v x y) acc =
      cvh_all_vars x (cvh_all_vars y (if MEM v acc then acc else CONS v acc)))`;;
let cvh_vars_of = define `cvh_vars_of xs = ITLIST cvh_all_vars xs []`;;

(* Lines 66-77: b2n and gol. Excluded: neither is translated or used by the
   cv part of HOL4's file, and HOL Light has no SUM over lists. *)

(* Lines 79-129. *)
let cvh_eval_bool_exp = define
  `(cvh_eval_bool_exp Cvh_True tv <=> T) /\
   (cvh_eval_bool_exp Cvh_False tv <=> F) /\
   (cvh_eval_bool_exp (Cvh_Var v) tv <=> MEM v tv) /\
   (cvh_eval_bool_exp (Cvh_Not x) tv <=> ~cvh_eval_bool_exp x tv) /\
   (cvh_eval_bool_exp (Cvh_Or x y) tv <=>
      cvh_eval_bool_exp x tv \/ cvh_eval_bool_exp y tv) /\
   (cvh_eval_bool_exp (Cvh_And x y) tv <=>
      cvh_eval_bool_exp x tv /\ cvh_eval_bool_exp y tv) /\
   (cvh_eval_bool_exp (Cvh_If v x y) tv <=>
      if MEM v tv then cvh_eval_bool_exp x tv else cvh_eval_bool_exp y tv)`;;
let cvh_sum_bool_exps = define
  `(cvh_sum_bool_exps [] tv = 0) /\
   (cvh_sum_bool_exps (CONS e es) tv =
      if cvh_eval_bool_exp e tv then 1 + cvh_sum_bool_exps es tv
      else cvh_sum_bool_exps es tv)`;;
let cvh_decide_gol = define
  `(cvh_decide_gol (CONS v vs) y2 rest tv =
      cvh_smartif v (cvh_decide_gol vs y2 rest (CONS v tv))
                    (cvh_decide_gol vs y2 rest tv)) /\
   (cvh_decide_gol [] y2 rest tv =
      let n = cvh_sum_bool_exps rest tv in
      if n = 3 then Cvh_True else
      if cvh_eval_bool_exp y2 tv /\ n = 2 then Cvh_True else Cvh_False)`;;
let cvh_is_eq = define
  `(cvh_is_eq (CONS v vs) e1 e2 tv <=>
      cvh_is_eq vs e1 e2 (CONS v tv) /\ cvh_is_eq vs e1 e2 tv) /\
   (cvh_is_eq [] e1 e2 tv <=>
      (cvh_eval_bool_exp e1 tv <=> cvh_eval_bool_exp e2 tv))`;;
let cvh_is_eq_bool_exp = define
  `cvh_is_eq_bool_exp e1 e2 =
     let vs = cvh_all_vars e1 (cvh_all_vars e2 []) in cvh_is_eq vs e1 e2 []`;;
let cvh_bool_exp_gol = define
  `cvh_bool_exp_gol x1 x2 x3 y1 y2 y3 z1 z2 z3 =
     let vs = cvh_vars_of [x1;x2;x3;y1;y2;y3;z1;z2;z3] in
     cvh_decide_gol vs y2 [x1;x2;x3;y1;y3;z1;z2;z3] []`;;

(* Lines 131-132. *)
let cvh_bool_exp_gol_eq = REWRITE_RULE[cvh_vars_of; ITLIST] cvh_bool_exp_gol;;

(* Lines 142-149. *)
cval_test "trans eval_bool_exp" (fun () -> ignore(cval_trans cvh_eval_bool_exp));;
cval_test "trans sum_bool_exps" (fun () -> ignore(cval_trans cvh_sum_bool_exps));;
cval_test "trans SmartIf" (fun () -> ignore(cval_trans cvh_smartif));;
cval_test "trans decide_gol" (fun () -> ignore(cval_trans cvh_decide_gol));;
cval_test "trans all_vars" (fun () -> ignore(cval_trans cvh_all_vars));;
cval_test "trans bool_exp_gol_eq" (fun () -> ignore(cval_trans cvh_bool_exp_gol_eq));;
cval_test "trans is_eq" (fun () -> ignore(cval_trans cvh_is_eq));;
cval_test "trans is_eq_bool_exp" (fun () -> ignore(cval_trans cvh_is_eq_bool_exp));;

(* Lines 151-156. *)
cvh_evaluates "eval bool_exp_gol"
  `cvh_bool_exp_gol Cvh_False (Cvh_Var (Cvh_gB 1)) Cvh_False
                    (Cvh_Var (Cvh_gA 1)) Cvh_False (Cvh_Var (Cvh_gA 2))
                    (Cvh_Var (Cvh_gA 1)) Cvh_False (Cvh_Var (Cvh_gB 1))`;;
cval_test_eq "eval is_eq_bool_exp 1"
  (fun () -> cval_eval
     `cvh_is_eq_bool_exp Cvh_False (Cvh_Or (Cvh_Var (Cvh_gA 1)) (Cvh_Not (Cvh_Var (Cvh_gA 1))))`)
  `cvh_is_eq_bool_exp Cvh_False (Cvh_Or (Cvh_Var (Cvh_gA 1)) (Cvh_Not (Cvh_Var (Cvh_gA 1))))
   <=> F`;;
cval_test_eq "eval is_eq_bool_exp 2"
  (fun () -> cval_eval
     `cvh_is_eq_bool_exp (Cvh_And (Cvh_Var (Cvh_gA 1)) (Cvh_Var (Cvh_gB 1)))
                         (Cvh_And (Cvh_Var (Cvh_gB 1)) (Cvh_Var (Cvh_gA 1)))`)
  `cvh_is_eq_bool_exp (Cvh_And (Cvh_Var (Cvh_gA 1)) (Cvh_Var (Cvh_gB 1)))
                      (Cvh_And (Cvh_Var (Cvh_gB 1)) (Cvh_Var (Cvh_gA 1))) <=> T`;;

(* Lines 158-183. Adapted: HOL Light's define does not accept the
   overlapping clauses of next_row and next_frame (the catch-all last
   clause); a match gives HOL4's first-match reading. HOL Light has no K
   combinator: MAP (K False) is MAP (\a. Cvh_False). *)
let cvh_next_row = define
  `cvh_next_row xs ys zs =
     match (xs, ys, zs) with
       (CONS x1 (CONS x2 (CONS x3 xs')), CONS y1 (CONS y2 (CONS y3 ys')),
        CONS z1 (CONS z2 (CONS z3 zs'))) ->
         CONS (cvh_bool_exp_gol x1 x2 x3 y1 y2 y3 z1 z2 z3)
              (cvh_next_row (CONS x2 (CONS x3 xs')) (CONS y2 (CONS y3 ys'))
                            (CONS z2 (CONS z3 zs')))
     | ([x1; x2], [y1; y2], [z1; z2]) ->
         [cvh_bool_exp_gol x1 x2 Cvh_False y1 y2 Cvh_False z1 z2 Cvh_False]
     | _ -> []`;;
let cvh_next_frame = define
  `cvh_next_frame xs =
     match xs with
       CONS x (CONS y (CONS z rest)) ->
         CONS (cvh_next_row (CONS Cvh_False x) (CONS Cvh_False y) (CONS Cvh_False z))
              (cvh_next_frame (CONS y (CONS z rest)))
     | [x; y] ->
         [cvh_next_row (CONS Cvh_False x) (CONS Cvh_False y)
                       (CONS Cvh_False (MAP (\a. Cvh_False) y))]
     | _ -> []`;;
let cvh_next_sim = define
  `(cvh_next_sim [] = []) /\
   (cvh_next_sim (CONS x xs) =
      cvh_next_frame (CONS (MAP (\a. Cvh_False) x) (CONS x xs)))`;;
cval_test "trans next_row" (fun () -> ignore(cval_trans cvh_next_row));;
cval_test "auto next_frame" (fun () -> ignore(cval_auto_trans cvh_next_frame));;
cval_test "trans next_sim" (fun () -> ignore(cval_trans cvh_next_sim));;

(* Lines 185-187. *)
cvh_evaluates "eval next_sim"
  `cvh_next_sim [[Cvh_False; Cvh_Var (Cvh_gA 1); Cvh_False];
                 [Cvh_Var (Cvh_gA 1); Cvh_Var (Cvh_gA 1); Cvh_Var (Cvh_gB 1)];
                 [Cvh_False; Cvh_Var (Cvh_gA 1); Cvh_False]]`;;

cval_test_summary "hol4_gol";;
