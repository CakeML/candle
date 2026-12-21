(* ========================================================================= *)
(* 4CT/cval/part1_cv_present.ml                                              *)
(*                                                                           *)
(* The interpreter of the presentation scripts (present_eval.ml) with its    *)
(* evaluations by cv code (candle/cval/cval.ml) instead of call-by-value:    *)
(*                                                                           *)
(*   - the side conditions of the Reducible, Hubcap and Similar steps are    *)
(*     assumed while the script runs (as in present_eval.ml's parallel       *)
(*     mode), then proved in batches, each batch the conjunction of its      *)
(*     side conditions evaluated once, and discharged by PROVE_HYP;          *)
(*   - the goals of a Pcase step and of the script's first step are reduced  *)
(*     by evaluating their closed data subterms (good_split, split_part,     *)
(*     the conditional on good_split, pcons_), leaving succeeds_in and       *)
(*     successful.                                                           *)
(*                                                                           *)
(* hubcap_fit and the bound checks it calls (hubcap.ml) are translated at    *)
(* redp = redpart the_quiz_tree, by part1_cv_redpart.ml's abbreviations.     *)
(* p1cv_prove_exclude n steps proves excluded_arity (:A) n.                  *)
(* ========================================================================= *)

needs "4CT/cval/part1_cv_redpart.ml";;
needs "4CT/present_steps_type.ml";;
needs "4CT/presentations_data.ml";;

(* ------------------------------------------------------------------------- *)
(* The Hubcap side condition's functions at redp = redpart the_quiz_tree.    *)
(* ------------------------------------------------------------------------- *)

let p1cv_hubcap_defs =
  [check_dbound2_rec; check_dbound2; check_2dbound2_rec; check_2dbound2;
   hubcap_fit];;
let p1cv_hubcap_abbrevs = map p1cv_redp_abbrev p1cv_hubcap_defs;;
let [P1CV_CHECK_DBOUND2_REC; P1CV_CHECK_DBOUND2; P1CV_CHECK_2DBOUND2_REC;
     P1CV_CHECK_2DBOUND2; P1CV_HUBCAP_FIT] =
  map (p1cv_redp_fo p1cv_hubcap_abbrevs) p1cv_hubcap_defs;;

(* A recursion on its fuel (last argument) whose HD and TL come after their  *)
(* tests: its precondition holds, by induction on the fuel.                  *)
let p1cv_fuel_pre_prove pre =
  let pc, args = strip_comb(lhs(snd(strip_forall(concl pre)))) in
  let vs = map2 (fun i a -> mk_var("y" ^ string_of_int i, type_of a))
                (1--length args) args in
  let th = prove(list_mk_forall(last vs :: butlast vs, list_mk_comb(pc, vs)),
    INDUCT_TAC THEN REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[pre] THEN
    REWRITE_TAC[NOT_SUC; SUC_INJ] THEN REPEAT STRIP_TAC THEN cval_unwind_tac THEN
    RULE_ASSUM_TAC(REWRITE_RULE[]) THEN ASM_REWRITE_TAC[]) in
  cval_pre_add (EQT_INTRO (SPEC_ALL th)); th;;

(* check_dbound2 and check_2dbound2 take num_of_int of an integer after      *)
(* testing that it is not negative.                                          *)
let p1cv_guarded_pre_prove pre =
  let pc, args = strip_comb(lhs(snd(strip_forall(concl pre)))) in
  let vs = map2 (fun i a -> mk_var("y" ^ string_of_int i, type_of a))
                (1--length args) args in
  let th = prove(list_mk_forall(vs, list_mk_comb(pc, vs)),
                 REWRITE_TAC[pre; INT_NOT_LT]) in
  cval_pre_add (EQT_INTRO (SPEC_ALL th)); th;;

let P1CV_PRE_CHECK_DBOUND2_REC =
  p1cv_fuel_pre_prove (p2cv_trans P1CV_CHECK_DBOUND2_REC);;
let P1CV_PRE_CHECK_2DBOUND2_REC =
  p1cv_fuel_pre_prove (p2cv_trans P1CV_CHECK_2DBOUND2_REC);;
let P1CV_PRE_CHECK_DBOUND2 =
  p1cv_guarded_pre_prove (p2cv_trans P1CV_CHECK_DBOUND2);;
let P1CV_PRE_CHECK_2DBOUND2 =
  p1cv_guarded_pre_prove (p2cv_trans P1CV_CHECK_2DBOUND2);;

let p1cv_hubcap_fit_pre = p2cv_trans P1CV_HUBCAP_FIT;;

let P1CV_PRE_HUBCAP_FIT = prove
 (`!hc rf nhub p. cval_pre_p1cv_hubcap_fit rf nhub p hc`,
  MATCH_MP_TAC hubcap_INDUCT THEN REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[p1cv_hubcap_fit_pre] THEN
  REWRITE_TAC[distinctness "hubcap"; injectivity "hubcap"] THEN
  REPEAT STRIP_TAC THEN cval_unwind_tac THEN ASM_REWRITE_TAC[]);;

cval_pre_add (EQT_INTRO (SPEC_ALL P1CV_PRE_HUBCAP_FIT));;

let p1cv_hubcap_cover_tr = p2cv_trans hubcap_cover;;

(* The functions a Pcase step evaluates in its goal.  split_range chooses   *)
(* between two functions by a conditional, and a cv value is not a          *)
(* function: its equation with the conditional outside the application.    *)
let P1CV_SPLIT_RANGE = prove
 (`!k lo r. split_range k lo r =
            if lo then meet_range (prange_lo k) r
            else meet_range (prange_hi k) r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[split_range] THEN COND_CASES_TAC THEN
  REWRITE_TAC[]);;

cval_auto_defs := P1CV_SPLIT_RANGE :: !cval_auto_defs;;

let p1cv_good_split_tr = p2cv_trans good_split;;
let p1cv_split_part_tr = p2cv_trans split_part;;

(* ------------------------------------------------------------------------- *)
(* Side conditions: a batch is proved by one evaluation of its conjunction   *)
(* (the quiz tree's value enters each evaluation once).                      *)
(* ------------------------------------------------------------------------- *)

let p1cv_side_fold = PURE_REWRITE_CONV (map GSYM p1cv_hubcap_abbrevs);;

let p1cv_side_batch ws =
  let th1 = p1cv_side_fold (list_mk_conj ws) in
  let th2 = p1cv_eval_true_conv (rand(concl th1)) in
  let rec split n th = if n <= 1 then [th]
                       else CONJUNCT1 th :: split (n - 1) (CONJUNCT2 th) in
  split (length ws) (EQT_ELIM(TRANS th1 th2));;

let p1cv_batch_size = ref 250;;

let rec p1cv_side_batches ws =
  if ws = [] then [] else
  let n = min !p1cv_batch_size (length ws) in
  let b, rest = chop_list n ws in
  p1cv_side_batch b @ p1cv_side_batches rest;;

(* ------------------------------------------------------------------------- *)
(* Goals: the closed data subterms outside succeeds_in and successful        *)
(* evaluated, constructor terms left as they are. These terms are small (a   *)
(* few dozen nodes), so each cval_eval's fixed cost of encoding, collecting  *)
(* equations and decoding outweighs its computation; evaluating them by      *)
(* ../present_eval.ml's interpreter and its compset would be faster. They    *)
(* are evaluated by cv so that all of Part 1's evaluation is.                *)
(* ------------------------------------------------------------------------- *)

let p1cv_literal_consts =
  let heads ty =
    map (fun d -> fst(dest_const(repeat rator (rand(snd(strip_exists d))))))
        (disjuncts(snd(dest_forall(concl(cases ty))))) in
  heads "part" @ heads "prange";;

let p1cv_opaque_consts = ["succeeds_in"; "successful"; "check_reducibility"];;

let p1cv_const_names tm = map (fst o dest_const) (find_terms is_const tm);;

(* A subterm occurring more than once in the goal is evaluated once.         *)
let p1cv_goal_conv tm =
  let memo = ref [] in
  let eval tm =
    try assoc tm !memo with Failure _ ->
      let th = p1cv_eval_true_conv tm in
      memo := (tm, th) :: !memo; th in
  let rec conv tm =
    let ty = type_of tm in
    if frees tm = [] && type_vars_in_term tm = [] &&
       not (can dest_fun_ty ty) &&
       not (exists (fun c -> mem c p1cv_opaque_consts) (p1cv_const_names tm))
    then
      if forall (fun c -> mem c p1cv_literal_consts) (p1cv_const_names tm)
      then REFL tm else eval tm
    else if is_comb tm then COMB_CONV conv tm
    else REFL tm in
  conv tm;;

let P1CV_T_AND = TAUT `T /\ t <=> t`;;

(* ------------------------------------------------------------------------- *)
(* The interpreter (present_eval.ml's, the evaluations as above).            *)
(* ------------------------------------------------------------------------- *)

let p1cv_ploc_term = function
    Spoke -> `Pspoke` | Hat -> `Phat` | Fan1 -> `Pfan1` | Fan2 -> `Pfan2`
    | Fan3 -> `Pfan3`;;

let p1cv_int_term b =
  if b < 0 then
    mk_comb(`(--):int->int`, mk_comb(`(&):num->int`, mk_small_numeral (-b)))
  else mk_comb(`(&):num->int`, mk_small_numeral b);;

(* Coq `$[j1,j2]<=b ... $`: Hubcap2 (j1-1) (j2-1) b (...), outermost first   *)
let p1cv_hubcap_term items =
  itlist (fun it rest ->
            match it with
              Hc1(j,b) -> list_mk_comb(`Hubcap1`, [mk_small_numeral (j-1);
                                                   p1cv_int_term b; rest])
            | Hc2(j1,j2,b) ->
                list_mk_comb(`Hubcap2`
       , [mk_small_numeral (j1-1); mk_small_numeral (j2-1); p1cv_int_term b;
          rest]))
         items `Hubcap0`;;

let p1cv_step_count = ref 0;;
let p1cv_side_conditions = ref ([]:term list);;

let P1CV_SIDE_TAC (asl,w as g) =
  p1cv_side_conditions := w :: !p1cv_side_conditions; ACCEPT_TAC (ASSUME w) g;;

let p1cv_count_step name tac g =
  incr p1cv_step_count;
  try tac g
  with Failure s -> failwith
         (Printf.sprintf "P1CV step %d (%s): %s" !p1cv_step_count name s);;

let P1CV_PCASE_TAC lab loc j k lo block cont =
  p1cv_count_step "Pcase"
   (MATCH_MP_TAC(ISPECL
     [p1cv_ploc_term loc; mk_small_numeral (j-1); mk_small_numeral k;
                         (if lo then `T` else `F`)] SUCCEED_BY_SPLIT) THEN
    CONV_TAC(p1cv_goal_conv THENC GEN_REWRITE_CONV I [P1CV_T_AND]) THEN
    CONJ_TAC) THENL
  [block;
   (if lab = "_" then DISCH_THEN(K ALL_TAC) else DISCH_THEN(LABEL_TAC lab))
     THEN cont];;

let P1CV_REDUCIBLE_TAC =
  p1cv_count_step "Reducible"
   (MATCH_MP_TAC SUCCEED_BY_REDUCIBILITY THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; P1CV_SIDE_TAC]);;

let P1CV_HUBCAP_TAC items =
  p1cv_count_step "Hubcap"
   (MATCH_MP_TAC(ISPEC (p1cv_hubcap_term items) SUCCEED_BY_HUBCAP) THEN
   CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; P1CV_SIDE_TAC]);;

let P1CV_SIMILAR_TAC lab j mir =
  p1cv_count_step "Similar"
   (USE_THEN lab (fun th ->
      MATCH_MP_TAC(ISPECL
        [mk_small_numeral j; (if mir then `T` else `F`); rand(concl th)]
                          SUCCEED_BY_SIMILARITY) THEN
      CONJ_TAC THENL [ACCEPT_TAC th; P1CV_SIDE_TAC]));;

let rec p1cv_build_block d steps =
  match steps with
    (d', Pcase(lab,loc,j,k,lo)) :: rest when d' = d ->
      let (block, rest1) = p1cv_build_block (d+1) rest in
      let (cont, rest2) = p1cv_build_block d rest1 in
      (P1CV_PCASE_TAC lab loc j k lo block cont, rest2)
  | (d', Reducible) :: rest when d' = d -> (P1CV_REDUCIBLE_TAC, rest)
  | (d', Hubcap items) :: rest when d' = d -> (P1CV_HUBCAP_TAC items, rest)
  | (d', Similar(lab,j,mir)) :: rest when d' = d ->
    (P1CV_SIMILAR_TAC lab j mir, rest)
  | _ -> failwith "p1cv_build_block: malformed presentation";;

let P1CV_PRESENTATION_TAC steps =
  let (tac, rest) = p1cv_build_block 0 steps in
  if rest <> [] then failwith "P1CV_PRESENTATION_TAC: trailing steps" else
  MATCH_MP_TAC EXCLUDE_ARITY THEN DISCH_TAC THEN CONV_TAC p1cv_goal_conv THEN
  tac;;

(* excluded_arity (:A) n: the script from its side conditions (TAC_PROOF,    *)
(* since prove rejects hypotheses), the side conditions proved in batches    *)
(* and discharged; one that does not evaluate to T is an error.              *)
let p1cv_prove_exclude n steps =
  p1cv_step_count := 0; p1cv_side_conditions := [];
  let tm = mk_comb(`excluded_arity (:A)`, mk_small_numeral n) in
  let th0 = TAC_PROOF(([],tm), P1CV_PRESENTATION_TAC steps) in
  let sides = setify !p1cv_side_conditions in
  let th = itlist PROVE_HYP (p1cv_side_batches sides) th0 in
  if hyp th <> [] then
    failwith (Printf.sprintf "p1cv_prove_exclude %d: %d hypotheses left" n
                (length(hyp th)))
  else
  (Printf.printf "P1CV: exclude%d proved, %d steps, %d side conditions \
                  (%d distinct)\n%!"
     n !p1cv_step_count (length !p1cv_side_conditions) (length sides);
   if concl th = tm then th else EQ_MP (ALPHA (concl th) tm) th);;
