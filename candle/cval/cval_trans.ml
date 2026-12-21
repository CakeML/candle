(* ========================================================================= *)
(* The cval translator, part 5: translating definitions; evaluation.         *)
(*                                                                           *)
(* cval_trans def translates a definition f x1 .. xn = e (after the one-line *)
(* form of candle/cval/cval_oneline.ml): it defines cval_fn_f over :cval,   *)
(* proves                                                                    *)
(*                                                                           *)
(*   |- from (f x1 .. xn) = cval_fn_f (from1 x1) .. (fromn xn)               *)
(*                                                                           *)
(* (under cval_pre_f x1 .. xn if f is partial, cval_trans_pre) and adds it   *)
(* to the database. cval_eval tm proves |- pre ==> tm = v by Kernel.compute. *)
(*                                                                           *)
(* Adapted from HOL4's cv_repLib.sml (cv_rep_for) and cv_transLib.sml        *)
(* (src/num/theories/cv_compute/automation, BSD licence).                    *)
(* ========================================================================= *)

needs "candle/cval/cval_prim.ml";;

(* ------------------------------------------------------------------------- *)
(* The compute equations of the cv functions, by constant name.              *)
(* ------------------------------------------------------------------------- *)

let cval_code_db = ref ([] : (string * thm) list);;

let cval_code_add th =
  let c = fst(dest_const(repeat rator(lhs(snd(strip_forall(concl th)))))) in
  cval_code_db := (c, SPEC_ALL th) :: filter ((<>) c o fst) !cval_code_db;;

do_list cval_code_add [CVAL_EXP_EQ; cval_min_def; cval_max_def; cval_gcd_def;
  cval_abs_def; cval_int_neg_def; cval_int_lt_def; cval_int_add_def;
  cval_int_mul_def; cval_int_divup_def; cval_int_div_def; cval_int_rem_def];;

(* The constants a :cval term may use without a compute equation (HOL4's    *)
(* uninteresting in get_cv_consts): the cv primitives, LET, LET_END and the *)
(* numeral constructors.                                                     *)
let cval_primitive_names =
  ["Cexp_num"; "Cexp_pair"; "Cexp_add"; "Cexp_sub"; "Cexp_mul"; "Cexp_div";
   "Cexp_mod"; "Cexp_less"; "Cexp_if"; "Cexp_fst"; "Cexp_snd";
   "Cexp_ispair"; "Cexp_eq"; "LET"; "LET_END"; "NUMERAL"; "BIT0"; "BIT1";
   "_0"];;

(* The compute equations a :cval term needs, transitively. Any other        *)
(* constant must have a type built from :cval and ->, as in HOL4's          *)
(* get_cv_consts.                                                            *)
let cval_eqs_for tm =
  let rec cv_ty ty =
    not (is_vartype ty) &&
    (match dest_type ty with
       "fun",[a;b] -> cv_ty a && cv_ty b
     | "cval",[] -> true
     | _ -> false) in
  let rec consts acc tm =
    match tm with
      Var _ -> acc
    | Const(n,ty) ->
        if mem n cval_primitive_names || mem n acc then acc
        else if not (cv_ty ty) then
          failwith ("cval_eqs_for: encountered non-cv constant " ^ n ^ " : " ^
                    string_of_type ty)
        else n :: acc
    | Abs(_,b) -> consts acc b
    | Comb(f,x) -> consts (consts acc f) x in
  let rec collect todo found eqs =
    match todo with
      [] -> eqs
    | c::rest ->
        if mem c found then collect rest found eqs else
        let th = try assoc c !cval_code_db with Failure _ ->
                 failwith ("cval_eqs_for: no compute equation for " ^ c) in
        (* HOL4's get_code_eq_info prints this with print, at any verbosity. *)
        let uses = try consts [] (rhs(concl th)) with Failure s ->
          (print_string ("\nERROR: " ^ s ^ "\n");
           print_string "This appears in definition:\n\n";
           print_string (string_of_thm th);
           print_string "\n\n"; Format.print_flush (); failwith s) in
        collect (uses @ rest) (c::found) (th::eqs) in
  collect (consts [] tm) [] [];;

(* ------------------------------------------------------------------------- *)
(* Deriving a rep theorem for a term, with pre- and postprocessing           *)
(* (HOL4's cv_rep_for).                                                      *)
(* ------------------------------------------------------------------------- *)

(* Hooks set by candle/cval/cval_oneline.ml: preprocessing of paired        *)
(* abstractions (HOL4's fix_lam_pairs_conv), and of case terms, function    *)
(* and LET_END                                                               *)
(* (fix_case_conv; paired abstractions again, from inlining or case          *)
(* compilation).                                                             *)
let cval_lam_pairs_hook = ref (ALL_CONV : conv);;
let cval_preprocess_hook = ref (ALL_CONV : conv);;

(* The evaluator of closed HOL terms inside a cv term (HOL4's EVAL in        *)
(* eval_where_needed_conv): numeral arithmetic and dimindex of finite types, *)
(* extended by the conversions in cval_eval_convs.                           *)
let cval_eval_convs = ref ([] : conv list);;

let cval_closed_eval_conv tm =
  let sum = GEN_REWRITE_CONV I [DIMINDEX_FINITE_SUM] in
  let step t =
    itlist (fun c acc -> c ORELSEC acc) (DIMINDEX_CONV :: sum :: !cval_eval_convs)
      NO_CONV t in
  TRY_CONV (TOP_DEPTH_CONV step THENC NUM_REDUCE_CONV) tm;;

(* HOL4's eval_where_needed_conv: evaluate the argument of each Cexp_num     *)
(* that is not a numeral, and each conditional's test, which must evaluate   *)
(* to T or F.                                                                *)
let rec cval_eval_where_needed_conv tm =
  match tm with
    Comb(Const("Cexp_num",_),a) when not(is_numeral a) ->
      RAND_CONV cval_closed_eval_conv tm
  | Var _ | Const _ -> REFL tm
  | Abs _ -> ABS_CONV cval_eval_where_needed_conv tm
  | Comb _ when is_cond tm ->
      let b,_ = dest_cond tm in
      let lemma = cval_closed_eval_conv b in
      let cls = CONJUNCTS(SPEC_ALL COND_CLAUSES) in
      let use_th =
        let branch = rand(concl lemma) in
        if branch = `T` then el 0 cls else if branch = `F` then el 1 cls
        else failwith ("cval_eval_where_needed_conv: unable to evaluate " ^
                       string_of_term b) in
      (RATOR_CONV(RATOR_CONV(RAND_CONV(K lemma))) THENC
       REWR_CONV use_th THENC cval_eval_where_needed_conv) tm
  | Comb _ ->
      (RATOR_CONV cval_eval_where_needed_conv THENC
       RAND_CONV cval_eval_where_needed_conv) tm;;

(* Fold arithmetic on numerals inside a :cval term (HOL4's                   *)
(* cv_arith_rewrite_conv, also folding Cexp_less and Cexp_eq), then HOL4's   *)
(* eval_where_needed_conv and cv_postprocess.                                *)
let cval_fold_conv =
  let ops = [cexp_add_def; cexp_sub_def; cexp_mul_def; cexp_div_def;
             cexp_mod_def; cexp_less_def; cexp_eq_def] in
  let is_lit t = try is_numeral(rand t) && fst(dest_const(rator t)) = "Cexp_num"
                 with Failure _ -> false in
  let fold tm =
    match tm with
      Comb(Comb(Const(n,_),a),b)
        when mem n ["Cexp_add";"Cexp_sub";"Cexp_mul";"Cexp_div";"Cexp_mod";
                    "Cexp_less";"Cexp_eq"] && is_lit a && is_lit b ->
        (GEN_REWRITE_CONV I ops THENC REWRITE_CONV[CVAL_INJ] THENC
         NUM_REDUCE_CONV THENC REWRITE_CONV[] THENC NUM_REDUCE_CONV) tm
    | _ -> failwith "cval_fold_conv" in
  TOP_DEPTH_CONV fold THENC cval_eval_where_needed_conv THENC
  REWRITE_CONV[CVAL_IF_SAME];;

(* HOL4's SIMP_CONV std_ss (cv_repLib), in part: the simplifier with        *)
(* numeral reduction (REDUCE_ss), unwinding (bool_ss's UNWIND_ss) and the    *)
(* constructor facts of pairs, options and sums with their tests and         *)
(* destructors (PAIR_ss, OPTION_ss, SUM_ss). Not ported: ARITH_RWTS_ss, the  *)
(* rewrites of arithmeticTheory, COMBIN_ss.                                  *)
let cval_std_simp_conv =
  let thms = [PAIR_EQ; FST; SND; cval_is_some_def; cval_the_def;
              cval_isl_def; cval_isr_def; UNWIND_THM1; UNWIND_THM2;
              FORALL_UNWIND_THM1; FORALL_UNWIND_THM2] @
             flat (map (fun n -> [distinctness n; injectivity n])
                       ["option"; "sum"]) in
  fun tm ->
    let ss = itlist (uncurry ss_of_conv) num_red_conv_list (basic_ss []) in
    SIMPLIFY_CONV ss thms tm;;

let cval_pre_simp_conv () =
  DEPTH_CONV BETA_CONV THENC
  REWRITE_CONV (!cval_pre_db @ [CVAL_LT_ZERO]) THENC
  REWRITE_CONV[GSYM cval_implies_def] THENC
  cval_std_simp_conv THENC
  REWRITE_CONV[cval_implies_def];;

(* Preprocessing in HOL4's order (cv_rep_for's preprocess_conv): paired      *)
(* abstractions, inline rewrites, then case terms.                           *)
let cval_rep_for hyps tm =
  let pre_th = (!cval_lam_pairs_hook THENC
                REWRITE_CONV !cval_inline_db THENC
                !cval_preprocess_hook THENC
                GEN_REWRITE_CONV DEPTH_CONV [CVAL_IF_EQ_ZERO]) tm in
  let tm' = rhs(concl pre_th) in
  let th0 = cval_tm_to_cv hyps tm' in
  let th1 = CONV_RULE (cval_rep_hol_tm_conv (K(SYM pre_th))) th0 in
  let th2 = CONV_RULE (cval_rep_pre_conv (cval_pre_simp_conv ())) th1 in
  CONV_RULE (cval_rep_cv_tm_conv (DEPTH_CONV BETA_CONV THENC cval_fold_conv))
            th2;;

(* ------------------------------------------------------------------------- *)
(* Translating a definition.                                                 *)
(* ------------------------------------------------------------------------- *)

(* Names the translator has defined or is about to define.                   *)
let cval_own_names = ref ([] : string list);;

(* A function translated again after cval_rep_delete gets new constants, as  *)
(* HOL4's does in a new theory: base_1, base_2, ... A translation repeated   *)
(* after a failure (e.g. cval_trans_pre after cval_trans) defines the same   *)
(* constants again with the same terms, which HOL Light accepts.             *)
let cval_fresh_name deleted base =
  if not deleted then base else
  let rec go k =
    let n = base ^ "_" ^ string_of_int k in
    if can get_const_type n then go (k + 1) else n in
  go 1;;

(* The names given to the translations of instances of constants, with the  *)
(* instance's type. The cv functions of two instances (e.g. one function at *)
(* two word widths) have the same type and different equations, and HOL     *)
(* Light cannot redefine a constant: another instance gets the next free    *)
(* name base_1, base_2, ...                                                  *)
let cval_instance_names = ref ([] : (string * hol_type) list);;

let cval_instance_name f base =
  let ty = type_of f in
  let other n = try assoc n !cval_instance_names <> ty with Failure _ -> false in
  let rec go k =
    let n = base ^ "_" ^ string_of_int k in
    if can get_const_type n && not (mem (n,ty) !cval_instance_names)
    then go (k + 1) else n in
  let n = if other base then go 1 else base in
  if not (mem (n,ty) !cval_instance_names) then
    cval_instance_names := (n,ty) :: !cval_instance_names;
  n;;

let cval_fn_deleted f = mem ("cval_fn_" ^ fst(dest_const f)) !cval_rep_deleted;;
let cval_fn_name f =
  if cval_fn_deleted f then cval_fresh_name true ("cval_fn_" ^ fst(dest_const f))
  else cval_instance_name f ("cval_fn_" ^ fst(dest_const f));;
let cval_pre_name f =
  if cval_fn_deleted f then cval_fresh_name true ("cval_pre_" ^ fst(dest_const f))
  else cval_instance_name f ("cval_pre_" ^ fst(dest_const f));;

let cval_check_unused name =
  if can get_const_type name && not (mem name !cval_own_names) then
    failwith ("cval_trans: the constant " ^ name ^ " already exists; " ^
              "delete its translation or translate under another name")
  else cval_own_names := insert name !cval_own_names;;

(* For an equation f x1 .. xn = e, the assumption that a recursive call      *)
(* f y1 .. yn is translated by a variable cv_f, under the precondition that  *)
(* from (f y1 .. yn) = cv_f (from1 y1) .. (fromn yn) (HOL4's mk_assum_for).  *)
let cval_mk_assum eq =
  let l = lhs eq in
  let f,args = strip_comb l in
  let assum v n =
    mk_cval_rep (mk_var("p_" ^ n, bool_ty)) (mk_var("cv_" ^ n, `:cval`))
                (cval_from_for (type_of v)) v in
  let arg_assums = map2 assum args (cval_distinct_names args) in
  let cvs = map (fun a -> cval_rep_cv_tm a) arg_assums in
  let cv_f = mk_var("cv_" ^ fst(dest_const f),
                    itlist (fun _ ty -> mk_fun_ty `:cval` ty) args `:cval`) in
  let target_from = cval_from_for (type_of l) in
  let cv_lhs = list_mk_comb(cv_f, cvs) in
  let cv_lhs_from = list_mk_comb(cv_f,
                      map (fun a -> mk_comb(cval_rep_from a, cval_rep_hol_tm a))
                          arg_assums) in
  let assum_eq = mk_eq(mk_comb(target_from, l), cv_lhs_from) in
  let p = list_mk_conj(map cval_rep_pre arg_assums @ [assum_eq]) in
  let a = if arg_assums = [] then `T` else list_mk_conj arg_assums in
  let goal = mk_imp(a, mk_cval_rep p cv_lhs target_from l) in
  let th = prove(goal, REWRITE_TAC[cval_rep_def] THEN
                       REPEAT STRIP_TAC THEN ASM_MESON_TAC[]) in
  cv_f, (l, th);;

(* The head of a definition the translator makes (a precondition, a          *)
(* constant's cv function): the constant if a repeated translation has       *)
(* defined it already (new_definition and new_inductive_definition then      *)
(* return the existing definition, pair.ml), else a variable.                *)
let cval_pre_var name ty =
  try mk_mconst(name, ty) with Failure _ -> mk_var(name, ty);;

(* The precondition's rule (HOL4's make_pre_imp): in the precondition pre_tm *)
(* of the equation with left side l, each recursive equation                 *)
(* from (f ys) = cv_f (from ys) becomes pv ys; the rule is                   *)
(* !args. pre' ==> pv args.                                                  *)
let cval_pre_rule pv l cv_f pre_tm =
  let f,args = strip_comb l in
  let rec repl tm =
    if is_eq tm && (try fst(strip_comb(rhs tm)) = cv_f with Failure _ -> false)
       && (try fst(strip_comb(rand(lhs tm))) = f with Failure _ -> false)
    then list_mk_comb(pv, snd(strip_comb(rand(lhs tm))))
    else match tm with
      Comb(a,b) -> mk_comb(repl a, repl b)
    | Abs(v,b) -> mk_abs(v, repl b)
    | _ -> tm in
  list_mk_forall(args, mk_imp(repl pre_tm, list_mk_comb(pv,args)));;

(* HOL4's mk_pre_vars: the names of the preconditions of the functions fs,   *)
(* the defaults cval_pre_<f> for "" or "-", otherwise one name per function, *)
(* separated by spaces or commas.                                            *)
let cval_pre_names name fs =
  if name = "" || name = "-" then map cval_pre_name fs else
  let rec toks cur acc cs =
    let acc' = if cur = [] then acc else implode(rev cur) :: acc in
    match cs with
      [] -> rev acc'
    | c::t -> if c = " " || c = "," then toks [] acc' t else toks (c::cur) acc t in
  let names = toks [] [] (explode name) in
  if length names <> length fs then
    failwith ("cval_trans_pre: " ^ string_of_int (length fs) ^ " functions, " ^
              string_of_int (length names) ^ " precondition names; give one " ^
              "name per function, separated by spaces, e.g. \"f_pre g_pre\"")
  else names;;

(* The cases theorem of an explicit precondition, as HOL4's Hol_reln gives   *)
(* it: !args. pre args <=> body, over the functions' own argument names.     *)
let cval_pre_cases cases argss =
  end_itlist CONJ
    (map2 (fun c args -> GENL args (SPECL args
             (REWRITE_RULE[UNWIND_THM1; UNWIND_THM2] c)))
          (CONJUNCTS cases) argss);;

(* HOL4's print_pre_goal: the statement that makes the preconditions total, *)
(* to be proved and registered with cval_pre_add.                            *)
let cval_print_pre_goal fs cases =
  let goal c = let vs, b = strip_forall c in list_mk_forall(vs, lhand b) in
  let lemma g =
    let pc = fst(dest_const(repeat rator (snd(strip_forall g)))) in
    "let " ^ pc ^ "_thm = prove\n (`" ^ string_of_term g ^ "`,\n  ...);;\n" ^
    "cval_pre_add (EQT_INTRO (SPEC_ALL " ^ pc ^ "_thm));;\n\n" in
  cval_print Cval_silent
    ("\nWARNING: definition of " ^
     String.concat ", " (map (fst o dest_const) fs) ^ " has a precondition.\n" ^
     "You can set up the precondition proof as follows:\n\n" ^
     String.concat "" (map (lemma o goal) (conjuncts(concl cases))));;

(* HOL4's report when a precondition is not proved total (make_ind_thm):    *)
(* the statement tried, !pvs. rules ==> (!args1. pv1 args1) /\ ..           *)
let cval_print_pre_failure pvs rules_tm argss =
  let tm = list_mk_forall(pvs, mk_imp(rules_tm,
             list_mk_conj(map2 (fun pv args -> list_mk_forall(args,
                                  list_mk_comb(pv, args))) pvs argss))) in
  cval_print Cval_silent "\nERROR: failed to prove precondition.\n";
  cval_indent_print_term Cval_silent "\n" "\n\n" tm;
  cval_print Cval_silent
    "Stopping. Use cval_trans_pre instead (or one of its variants).\n";;

(* HOL4's report of the cv functions a translation defined (cv_trans_any). *)
let cval_print_cv_defs defs =
  cval_print Cval_verbose "Defined cv functions:\n";
  cval_print Cval_verbose "\n";
  do_list (cval_indent_print_thm Cval_verbose "" "\n\n") defs;;

(* HOL4's store_cv_result: the rep theorems of the functions fs, stored in   *)
(* the rep database under names (one entry per function; HOL4 saves one      *)
(* theorem).                                                                 *)
let cval_store_result names fs ress =
  cval_print Cval_verbose "Storing result:\n";
  cval_indent_print_thm Cval_verbose "\n" "\n\n" (end_itlist CONJ ress);
  do_list (uncurry cval_rep_add) (zip names ress);
  cval_print Cval_quiet
    ("Finished translating " ^ String.concat ", " (map (fst o dest_const) fs) ^
     ", stored in " ^ String.concat ", " names ^ "\n");;

(* ------------------------------------------------------------------------- *)
(* Proving a recursive precondition total: well-founded induction on the     *)
(* sum of cval_sum_size over the arguments' encodings, the arguments tupled.  *)
(* ------------------------------------------------------------------------- *)

(* Rewrites that evaluate from v for a value v; datatypes add theirs. *)
let cval_from_clauses = ref
  [CVAL_B2C; CVAL_FROM_PAIR; cval_from_option_def; cval_from_sum_def;
   cval_from_list_def; cval_from_unit_def; cval_from_char_def;
   cval_char_code_def; cval_from_int_def];;

(* Eliminates the assumptions v = t and t = v (v a variable not free in t)   *)
(* by substitution, splitting equations between pairs first.                 *)
let cval_unwind_tac =
  let step th =
    let c = concl th in
    if not (is_eq c) then failwith "cval_unwind_tac" else
    let l, r = dest_eq c in
    if is_pair l && is_pair r then STRIP_ASSUME_TAC(REWRITE_RULE[PAIR_EQ] th)
    else if is_var l && not (vfree_in l r) then SUBST_ALL_TAC th
    else if is_var r && not (vfree_in r l) then SUBST_ALL_TAC(SYM th)
    else failwith "cval_unwind_tac" in
  REPEAT(FIRST_X_ASSUM step);;

let CVAL_MEASURE_INDUCT = prove
 (`!(m:A->num) P. (!x. (!y. m y < m x ==> P y) ==> P x) ==> !x. P x`,
  REPEAT GEN_TAC THEN MP_TAC(ISPEC `m:A->num` WF_MEASURE) THEN
  REWRITE_TAC[WF_IND; MEASURE] THEN MESON_TAC[]);;

(* prove, the result keeping the hypotheses of the theorems tac uses: the   *)
(* precondition rules, assumed (cval_pre_total_ind).                         *)
let cval_prove_hyp(t,tac) =
  let th = TAC_PROOF(([],t),tac) in
  if concl th = t then th else EQ_MP (ALPHA (concl th) t) th;;

(* The measure is the size of one argument, each tried in turn (as HOL4's   *)
(* make_measures), then the summed sizes of all.                             *)
let rec cval_prove_pre_total pre_c rules args =
  let n = length args in
  let ixss = (if n > 1 then map (fun i -> [i]) (0--(n - 1)) else []) @
             [0--(n - 1)] in
  tryfind (cval_prove_pre_total_with pre_c rules args) ixss

and cval_prove_pre_total_with pre_c rules args ixs =
  let tupty = end_itlist (fun a b -> mk_type("prod",[a;b])) (map type_of args) in
  let p = mk_var("cval_args", tupty) in
  let rec paths n t =
    if n = 1 then [t]
    else mk_icomb(mk_const("FST",[]), t) ::
         paths (n - 1) (mk_icomb(mk_const("SND",[]), t)) in
  let ps = paths (length args) p in
  let size a = mk_comb(`cval_sum_size`, mk_comb(cval_from_for(type_of a), a)) in
  let meas = mk_abs(p, end_itlist (mk_binop `(+):num->num->num`)
                                  (map (fun i -> size (el i ps)) ixs)) in
  let pred = mk_abs(p, list_mk_comb(pre_c, ps)) in
  let sizes = !cval_from_clauses @ [CVAL_SUM_SIZE_CLAUSES] in
  let th = cval_prove_hyp(mk_forall(p, mk_comb(pred, p)),
    MATCH_MP_TAC(ISPEC meas CVAL_MEASURE_INDUCT) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC rules THEN REPEAT STRIP_TAC THEN cval_unwind_tac THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC sizes THEN ASM_ARITH_TAC) in
  cval_prove_hyp(list_mk_forall(args, list_mk_comb(pre_c, args)),
                 MP_TAC th THEN REWRITE_TAC[FORALL_PAIR_THM]);;

(* The rep theorem, and for a partial function the cases theorem of its      *)
(* precondition.                                                             *)
type cval_result = Cval_total of thm | Cval_partial of thm * thm;;

(* Set by candle/cval/cval_oneline.ml: a definition by clauses in one-line  *)
(* form.                                                                     *)
let cval_oneline_hook = ref (fun (th:thm) -> th);;

(* ------------------------------------------------------------------------- *)
(* Mutual recursion: the cv functions are defined from one function          *)
(* cval_mfn_<f1>_.. of a selector Cexp_num i and the arguments padded with   *)
(* Cexp_num 0 to the largest arity; a selector other than Cexp_num i, i      *)
(* below the last index, selects the last function, in the dispatch and in   *)
(* the measures alike. Their compute code is their own equations, calling    *)
(* each other directly. Totality of the preconditions is proved jointly, by  *)
(* induction on a bound of the summed argument sizes, shared by all the      *)
(* functions.                                                                *)
(* ------------------------------------------------------------------------- *)

let cval_clause_head cl =
  repeat rator (lhs(snd(splitlist dest_imp (snd(strip_forall cl)))));;

let cval_arg_size args =
  if args = [] then `0` else
  end_itlist (mk_binop `(+):num->num->num`)
    (map (fun a -> mk_comb(`cval_sum_size`, mk_comb(cval_from_for(type_of a), a)))
         args);;

let cval_prove_pre_total_mutual pres rules argss =
  let n = mk_var("cval_n", `:num`) in
  let q = list_mk_conj(map2 (fun pc args ->
            list_mk_forall(args, mk_imp(mk_binop `(<):num->num->bool`
                                          (cval_arg_size args) n,
                                        list_mk_comb(pc, args)))) pres argss) in
  let sizes = !cval_from_clauses @ [CVAL_SUM_SIZE_CLAUSES] in
  let th = cval_prove_hyp(mk_forall(n, q),
    INDUCT_TAC THENL
     [REWRITE_TAC[LT];
      POP_ASSUM STRIP_ASSUME_TAC THEN
      REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
      FIRST (map MATCH_MP_TAC (CONJUNCTS rules)) THEN REPEAT STRIP_TAC THEN
      cval_unwind_tac THEN
      FIRST_ASSUM MATCH_MP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE sizes) THEN
      REWRITE_TAC sizes THEN ASM_ARITH_TAC]) in
  map2 (fun pc args ->
          let i = index pc pres in
          cval_prove_hyp(list_mk_forall(args, list_mk_comb(pc, args)),
                REPEAT GEN_TAC THEN
                MP_TAC(el i (CONJUNCTS(SPEC (mk_comb(`SUC`, cval_arg_size args)) th))) THEN
                DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC))
       pres argss;;

(* ------------------------------------------------------------------------- *)
(* Proving recursive preconditions total by induction (HOL4's make_ind_thm:  *)
(* match the induction theorem, apply a precondition rule, simplify). HOL4   *)
(* uses the function's own induction theorem; HOL Light keeps none, so the  *)
(* candidates are the induction theorems of the arguments' datatypes, each  *)
(* function inducting on its first argument of an inducted type.            *)
(* ------------------------------------------------------------------------- *)

let cval_prove_pre_total_by_ind ind pres rules argss =
  let cls = map (fun c -> let x, b = dest_forall c in x, b)
                (conjuncts(snd(dest_imp(snd(strip_forall(concl ind)))))) in
  let doms = map (type_of o fst) cls in
  let choose args =
    let rec pick j l = match l with
        [] -> failwith "no argument of an inducted type"
      | a::t -> (try let i = index true (map (fun d -> can (type_match d (type_of a)) [])
                                            doms) in (i, j)
                 with Failure _ -> pick (j + 1) t) in
    pick 0 args in
  let chosen = map choose argss in
  let tyi = itlist2 (fun args (i, j) acc ->
              type_match (el i doms) (type_of (el j args)) acc) argss chosen [] in
  let ind = INST_TYPE tyi ind in
  let cls = map (fun (x, b) -> inst tyi x, inst tyi b) cls in
  let qs = map (fun (i, (x, _)) ->
             let mine = filter (fun ((_, args), (i', _)) -> i' = i)
                               (zip (zip pres argss) chosen) in
             let body = if mine = [] then `T` else
               list_mk_conj(map (fun ((pc, args), (_, j)) ->
                 let a = el j args in
                 let others = filter ((<>) a) args in
                 list_mk_forall(others, subst [x, a] (list_mk_comb(pc, args))))
                 mine) in
             mk_forall(x, body)) (zip (0--(length cls - 1)) cls) in
  let tynames = setify (map (fun (x, _) -> fst(dest_type(type_of x))) cls) in
  let facts = itlist (fun n acc ->
                (try [injectivity n] with Failure _ -> []) @
                (try [distinctness n] with Failure _ -> []) @ acc) tynames [] in
  let subst_tac = cval_unwind_tac in
  let th = cval_prove_hyp(list_mk_conj qs,
    MATCH_MP_TAC ind THEN REPEAT STRIP_TAC THEN
    TRY(ACCEPT_TAC TRUTH) THEN
    FIRST (map MATCH_MP_TAC (CONJUNCTS rules)) THEN REPEAT STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE facts) THEN
    REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      check (fun th -> is_conj(concl th) || is_exists(concl th)))) THEN
    subst_tac THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]) in
  map (fun (pc, args) ->
         cval_prove_hyp(list_mk_forall(args, list_mk_comb(pc, args)),
                        MP_TAC th THEN MESON_TAC[]))
      (zip pres argss);;

let cval_arg_inductions argss =
  let tys = itlist (fun args acc -> union (map type_of args) acc) argss [] in
  let rec names ty acc =
    if is_vartype ty then acc else
    let n, tys = dest_type ty in
    let acc = if can (assoc n) !inductive_type_store then insert n acc else acc in
    itlist names tys acc in
  let ns = itlist names tys [] in
  map (fun n -> let _,ind,_ = assoc n !inductive_type_store in ind) ns;;

let cval_prove_pre_total_any pres rules argss measure_proof =
  let rec try_inds inds = match inds with
      [] -> measure_proof ()
    | ind::rest -> (try cval_prove_pre_total_by_ind ind pres rules argss
                    with Failure _ -> try_inds rest) in
  try_inds (cval_arg_inductions argss);;

(* HOL4's make_ind_thm for the automatic route: the preconditions as        *)
(* predicate variables pvs, |- !pvs. rules ==> (!args1. pv1 args1) /\ ..,    *)
(* proved with the rules assumed. No precondition constant is defined.       *)
let cval_pre_total_ind pvs rules_tm argss measure_proof =
  let rules = ASSUME rules_tm in
  let tots = cval_prove_pre_total_any pvs rules argss
               (fun () -> measure_proof rules) in
  GENL pvs (DISCH rules_tm (end_itlist CONJ tots));;

(* HOL4's instantiation of pre_ind (cv_trans_any): each predicate variable   *)
(* becomes its function's rep statement, and the steps |- pre ==> rep        *)
(* discharge the rules, leaving the rep theorems.                            *)
let cval_pre_total_apply tot argss steps =
  let abss = map2 (fun args th -> list_mk_abs(args, rand(concl th))) argss steps in
  let ind = SPECL abss tot in
  let beta = TOP_DEPTH_CONV BETA_CONV in
  let given = CONV_RULE beta (end_itlist CONJ (map2 GENL argss steps)) in
  let res = MP ind (EQ_MP (SYM(beta(lhand(concl ind)))) given) in
  map SPEC_ALL (CONJUNCTS(CONV_RULE beta res));;

(* ------------------------------------------------------------------------- *)
(* Preprocessing (HOL4's preprocess_def). adjust_def: clauses whose value is *)
(* a function without an encoding are applied to a fresh argument, so the    *)
(* function becomes first-order. check_arg_tys: an argument whose type has   *)
(* no encoding and contains a function type makes the definition             *)
(* higher-order, which the translator rejects.                               *)
(* ------------------------------------------------------------------------- *)

let rec cval_contains_fun_ty ty =
  can dest_fun_ty ty ||
  (not (is_vartype ty) && exists cval_contains_fun_ty (snd(dest_type ty)));;

let cval_has_from_to ty = can cval_from_to_for ty;;

let rec cval_adjust_def th =
  let cls = map SPEC_ALL (CONJUNCTS th) in
  let ty = type_of(lhs(concl(hd cls))) in
  if not (can dest_fun_ty ty) || cval_has_from_to ty then th else
  let aty = fst(dest_fun_ty ty) in
  let avoid = map (fun x -> mk_var(fst(dest_var x), aty))
                  (itlist (union o frees o concl) cls []) in
  let v = variant avoid (mk_var("arg", aty)) in
  let adj c = GEN_ALL(CONV_RULE (RAND_CONV (PURE_REWRITE_CONV[COND_RATOR] THENC
                                            DEPTH_CONV BETA_CONV))
                                (AP_THM c v)) in
  cval_adjust_def (end_itlist CONJ (map adj cls));;

let cval_check_arg_tys eq =
  let c, args = strip_comb(lhs(concl eq)) in
  let bad = filter (fun a -> not (cval_has_from_to (type_of a)) &&
                             cval_contains_fun_ty (type_of a)) args in
  if bad <> [] then
   (cval_print Cval_silent
      ("Definition of " ^ fst(dest_const c) ^
       " is higher-order due to the following arguments:\n");
    do_list (fun a -> cval_print Cval_silent
               ("\n  " ^ string_of_term a ^ ":" ^ string_of_type(type_of a) ^ "\n"))
            bad;
    cval_print Cval_silent "\n";
    failwith ("cval_trans: the definition of " ^ fst(dest_const c) ^
              " is higher-order in its arguments " ^
              String.concat ", " (map (fun a -> string_of_term a ^ ":" ^
                                        string_of_type(type_of a)) bad)));;

(* HOL4's measure_args and get_measures: the user chooses the argument whose *)
(* size decreases, argument (el i args) (from 0) of the i-th function of     *)
(* def, by marking it with I in every clause's left side; the translation   *)
(* then tries only that measure.                                             *)
let cval_is_I tm =
  is_comb tm && is_const(rator tm) && fst(dest_const(rator tm)) = "I";;

let cval_clause_heads eqs =
  rev(itlist (fun e acc -> let c = repeat rator (lhs(concl e)) in
                           if mem c acc then acc else c :: acc) (rev eqs) []);;

let cval_measure_args args def =
  let eqs = map SPEC_ALL (CONJUNCTS def) in
  let ts = zip (cval_clause_heads eqs) args in
  let annotate eq =
    let c, xs = strip_comb(lhs(concl eq)) in
    let i = assoc c ts in
    CONV_RULE (LAND_CONV (funpow (length xs - i - 1) RATOR_CONV
                            (RAND_CONV (REWR_CONV (GSYM I_THM))))) eq in
  end_itlist CONJ (map annotate eqs);;

let cval_get_measures eqs =
  let eqs = map SPEC_ALL eqs in
  let find_I c =
    let eq = find (fun e -> repeat rator (lhs(concl e)) = c) eqs in
    let args = snd(strip_comb(lhs(concl eq))) in
    let rec index i l = match l with
        [] -> -1
      | a::t -> if cval_is_I a then i else index (i + 1) t in
    index 0 args, length args in
  let locs = map find_I (cval_clause_heads eqs) in
  if forall (fun (n,_) -> n >= 0) locs then Some locs else None;;

let cval_strip_measures ths =
  let eqs = map SPEC_ALL ths in
  if not (exists (fun e -> can (find_term cval_is_I) (lhs(concl e))) eqs)
  then ths, None else
  let mes = cval_get_measures eqs in
  map (GEN_ALL o CONV_RULE (LAND_CONV (PURE_REWRITE_CONV[I_THM]))) eqs, mes;;

(* Conditional equations (HOL4's preprocess_def): the clauses of def, a     *)
(* clause !xs. b ==> f xs = e with its guard b as a hypothesis, kept on its *)
(* own theorem so that it reaches f's precondition only. Such a clause must *)
(* be its function's only one.                                               *)
let cval_split_clauses def =
  let cls = CONJUNCTS def in
  let heads = map (cval_clause_head o concl) cls in
  map2 (fun c h ->
    if not (is_imp(snd(strip_forall(concl c)))) then c
    else if length(filter ((=) h) heads) > 1 then
      failwith ("cval_trans: the conditional equation of " ^ fst(dest_const h) ^
                " must be its only clause")
    else UNDISCH_ALL(SPEC_ALL c)) cls heads;;

(* HOL4's trans_each: the hypotheses hs of a function's equation join the    *)
(* precondition of its rep theorem.                                          *)
let cval_discharge_conds hs th =
  if hs = [] then th else
  CONV_RULE (cval_rep_pre_conv (DEPTH_CONV BETA_CONV THENC REWRITE_CONV[]))
    (itlist (fun h th -> CONV_RULE (REWR_CONV CVAL_REP_MOVE) (DISCH h th)) hs th);;

let cval_trans_mutual allow_pre ths tac_opt =
  let rec uniq acc l =
    match l with
      [] -> rev acc
    | h::t -> if mem h acc then uniq acc t else uniq (h::acc) t in
  let heads = uniq [] (map (cval_clause_head o concl) ths) in
  let groups = map (fun c -> end_itlist CONJ
                     (filter (fun t -> cval_clause_head(concl t) = c) ths)) heads in
  let eqs = map (fun g -> SPEC_ALL (!cval_oneline_hook (cval_adjust_def g))) groups in
  do_list cval_check_arg_tys eqs;
  let fs = map (fun e -> fst(strip_comb(lhs(concl e)))) eqs in
  let argss = map (fun e -> snd(strip_comb(lhs(concl e)))) eqs in
  let fn_names = map cval_fn_name fs in
  let pre_names = match allow_pre with
                    Some s -> cval_pre_names s fs
                  | None -> map cval_pre_name fs in
  (* Named after the cv functions, whose names already distinguish an        *)
  (* instance (e.g. at another word width) and a translation after a delete. *)
  let gname = "cval_mfn_" ^ String.concat "_"
                (map (fun n -> String.sub n 8 (String.length n - 8)) fn_names) in
  do_list cval_check_unused
    (gname :: fn_names @ (if allow_pre = None then [] else pre_names));
  let assums = map (fun e -> cval_mk_assum (concl e)) eqs in
  let hyps = map snd assums and cv_fs = map fst assums in
  let ths1 = map2 (fun e g ->
               let th0 = cval_rep_for hyps (rhs(concl e)) in
               cval_discharge_conds (hyp g)
                 (CONV_RULE (cval_rep_hol_tm_conv (K(SYM e))) th0)) eqs groups in
  (* The merged function. *)
  let m = itlist (max o length) argss 0 in
  let gty = funpow (m + 1) (mk_fun_ty `:cval`) `:cval` in
  let gv = mk_var(gname, gty) in
  let sel = mk_var("cval_sel", `:cval`) in
  let ps = map (fun i -> mk_var("cval_x" ^ string_of_int i, `:cval`)) (1--m) in
  let num i = mk_comb(`Cexp_num`, mk_small_numeral i) in
  let call g i cs = list_mk_comb(g, num i :: cs @ replicate (num 0) (m - length cs)) in
  let as_g = map2 (fun cv_f i ->
               let k = length(fst(splitlist dest_fun_ty (type_of cv_f))) in
               let cs = map (fun j -> mk_var("cval_y" ^ string_of_int j, `:cval`))
                            (1--k) in
               list_mk_abs(cs, call gv i cs), cv_f) cv_fs (0--(length fs - 1)) in
  let bodies = map2 (fun th1 args ->
                 let froms = map (fun v -> mk_comb(cval_from_for(type_of v), v)) args in
                 let cs = fst(chop_list (length args) ps) in
                 let b = subst (zip cs froms) (cval_rep_cv_tm(concl th1)) in
                 if exists (fun v -> vfree_in v b) args then
                   failwith "cval_trans: an argument occurs other than through its encoding";
                 rhs(concl((DEPTH_CONV BETA_CONV) (subst as_g b))))
               ths1 argss in
  let rec dispatch i bs =
    match bs with
      [b] -> b
    | b::rest -> list_mk_comb(`Cexp_if`, [mk_comb(mk_comb(`Cexp_eq`, sel), num i);
                                          b; dispatch (i + 1) rest])
    | [] -> failwith "dispatch" in
  let g_eq = mk_eq(list_mk_comb(gv, sel :: ps), dispatch 0 bodies) in
  let tac = match tac_opt with
              Some t -> t
            | None -> cval_trivial_wf_tac ORELSE
                      cval_termination_tac_mutual (map length argss) in
  let g_def = cval_define gname g_eq (Some tac) in
  let gc = mk_const(gname, []) in
  let fn_defs = map2 (fun (fname, cv_f) i ->
                  let k = length(fst(splitlist dest_fun_ty (type_of cv_f))) in
                  let cs = fst(chop_list k ps) in
                  (* a repeated translation repeats the definition, which   *)
                  (* new_definition (pair.ml) accepts when its head is the  *)
                  (* constant                                               *)
                  let head = if can get_const_type fname
                             then mk_mconst(fname, type_of cv_f)
                             else mk_var(fname, type_of cv_f) in
                  new_definition(mk_eq(list_mk_comb(head, cs), call gc i cs)))
                (zip fn_names cv_fs) (0--(length fs - 1)) in
  let fn_cs = map (fun d -> repeat rator (lhs(snd(strip_forall(concl d))))) fn_defs in
  (* The equations of the cv functions, calling each other directly (HOL4's *)
  (* cv functions): the compute code, which never reaches the merged        *)
  (* function.                                                               *)
  let directs = map2 (fun (th1, args) fc ->
      let cs = fst(chop_list (length args) ps) in
      let froms = map (fun v -> mk_comb(cval_from_for(type_of v), v)) args in
      let b = subst (zip fn_cs cv_fs)
                (subst (zip cs froms) (cval_rep_cv_tm(concl th1))) in
      prove(mk_eq(list_mk_comb(fc, cs), b),
        REWRITE_TAC fn_defs THEN GEN_REWRITE_TAC LAND_CONV [g_def] THEN
        REWRITE_TAC[cexp_eq_def; CVAL_INJ] THEN CONV_TAC(DEPTH_CONV NUM_EQ_CONV) THEN
        REWRITE_TAC[cexp_if_def]))
    (zip ths1 argss) fn_cs in
  do_list cval_code_add directs;
  cval_print_cv_defs directs;
  (* The rep theorems with the cv functions defined. *)
  let ths4 = map2 (fun th1 (args, direct) ->
      let th2 = INST (zip fn_cs cv_fs) th1 in
      let froms = map (fun v -> mk_comb(cval_from_for(type_of v), v)) args in
      let cs = fst(chop_list (length args) ps) in
      let fold = SYM(INST (zip froms cs) direct) in
      let th3 = CONV_RULE (cval_rep_cv_tm_conv
                  (fun t -> let l = lhs(concl fold) in
                            if aconv t l then TRANS (ALPHA t l) fold
                            else failwith "cval_trans: the cv function's \
                                           equation does not fold")) th2 in
      CONV_RULE (REWR_CONV cval_rep_def) th3)
    ths1 (zip argss directs) in
  (* The preconditions: predicate variables on the automatic route, the     *)
  (* inductively defined constants on the explicit one.                     *)
  let pre_vs = map2 (fun pn args ->
                 let ty = itlist (mk_fun_ty o type_of) args bool_ty in
                 if allow_pre = None then mk_var(pn, ty) else cval_pre_var pn ty)
               pre_names argss in
  let rec repl tm =
    let try_call () =
      let l, r = dest_eq tm in
      let i = index (fst(strip_comb r)) fn_cs in
      if fst(strip_comb(rand l)) <> el i fs then fail() else
      list_mk_comb(el i pre_vs, snd(strip_comb(rand l))) in
    if is_eq tm && can try_call () then try_call ()
    else match tm with
      Comb(a,b) -> mk_comb(repl a, repl b)
    | Abs(v,b) -> mk_abs(v, repl b)
    | _ -> tm in
  let rules_tm = list_mk_conj(map2 (fun (th4, args) pv ->
                   list_mk_forall(args, mk_imp(repl(lhand(concl th4)),
                                               list_mk_comb(pv, args))))
                   (zip ths4 argss) pre_vs) in
  match allow_pre with
    None ->
      let tot = try cval_pre_total_ind pre_vs rules_tm argss
                      (fun rules -> cval_prove_pre_total_mutual pre_vs rules argss)
                with Failure _ ->
                 (cval_print_pre_failure pre_vs rules_tm argss;
                  failwith ("cval_trans: could not prove " ^
                            String.concat ", " pre_names ^ " total; use cval_trans_pre")) in
      let ress = cval_pre_total_apply tot argss ths4 in
      cval_store_result fn_names fs ress;
      Cval_total (end_itlist CONJ ress)
  | Some _ ->
      let fts = itlist (union o hyp) ths4 [] in
      let step = REPEAT GEN_TAC THEN DISCH_TAC THEN
                 FIRST (map MATCH_MP_TAC ths4) THEN ASM_REWRITE_TAC[] in
      let rules, ind, cases = new_inductive_definition rules_tm in
      let pre_cs = map (fun r -> repeat rator (rand(snd(strip_forall r))))
                       (conjuncts(concl rules)) in
      let goal = itlist (curry mk_imp) fts (list_mk_conj(map2 (fun (th4, args) pc ->
                   list_mk_forall(args, mk_imp(list_mk_comb(pc, args), rand(concl th4))))
                   (zip ths4 argss) pre_cs)) in
      let res = prove(goal,
        REPEAT DISCH_TAC THEN MATCH_MP_TAC ind THEN REPEAT CONJ_TAC THEN step) in
      let ress = map SPEC_ALL (CONJUNCTS(funpow (length fts) UNDISCH res)) in
      let cases = cval_pre_cases cases argss in
      cval_store_result fn_names fs ress;
      cval_print_pre_goal fs cases;
      Cval_partial(end_itlist CONJ ress, cases);;

(* A constant c = r (HOL4's is_no_arg_fun): the cv function takes an unused *)
(* argument, cval_fn_c v = cv, and c is represented by cval_fn_c (Cexp_num 0). *)
let cval_trans_const allow_pre eq_th =
  let c, r = dest_eq(concl eq_th) in
  let fn_name = cval_fn_name c in
  cval_check_unused fn_name;
  let th0 = cval_rep_for [] r in
  let th1 = cval_discharge_conds (hyp eq_th)
              (CONV_RULE (cval_rep_hol_tm_conv (K(SYM eq_th))) th0) in
  let cv = cval_rep_cv_tm(concl th1) in
  let v = mk_var("cval_unused", `:cval`) in
  let def = new_definition(mk_eq(mk_comb(cval_pre_var fn_name `:cval->cval`, v), cv)) in
  cval_code_add def;
  cval_print_cv_defs [def];
  let th2 = CONV_RULE (cval_rep_cv_tm_conv (K(SYM(SPEC `Cexp_num 0` def)))) th1 in
  let th3 = CONV_RULE (REWR_CONV cval_rep_def) th2 in
  let pre = cval_rep_pre(concl th2) in
  if pre = `T` then
    let res = MP th3 TRUTH in (cval_store_result [fn_name] [c] [res]; Cval_total res)
  else match allow_pre with
    Some s ->
      let pname = hd(cval_pre_names s [c]) in
      cval_check_unused pname;
      let pdef = new_definition(mk_eq(cval_pre_var pname bool_ty, pre)) in
      let res = CONV_RULE (LAND_CONV (REWR_CONV (SYM pdef))) th3 in
      cval_store_result [fn_name] [c] [res];
      cval_print_pre_goal [c] pdef;
      Cval_partial(res, pdef)
  | None ->
      let pv = mk_var(cval_pre_name c, bool_ty) in
      cval_print_pre_failure [pv] (mk_imp(pre, pv)) [[]];
      failwith ("cval_trans: precondition generated; use cval_trans_pre:\n" ^
                string_of_term pre);;

(* HOL4's cv_trans_simple_constant: a constant whose value translates to a  *)
(* number literal without a precondition is represented by that literal.     *)
let cval_trans_simple_constant th =
  let cls = CONJUNCTS th in
  if length cls <> 1 || hyp th <> [] then None else
  if not (is_eq(concl(SPEC_ALL(hd cls)))) then None else
  (* HOL4's preprocess_def: a function-valued constant becomes a function *)
  (* of an argument, so it is not a simple constant.                      *)
  let eq = SPEC_ALL (!cval_oneline_hook (cval_adjust_def (hd cls))) in
  let c, r = dest_eq(concl eq) in
  if not (is_const c) then None else
  try
    let th0 = cval_rep_for [] r in
    let th1 = CONV_RULE (cval_rep_hol_tm_conv (K(SYM eq)) THENC
                         cval_rep_cv_tm_conv
                           (PURE_REWRITE_CONV[cexp_fst_def; cexp_snd_def])) th0 in
    let cv = cval_rep_cv_tm(concl th1) in
    if cval_rep_pre(concl th1) <> `T` ||
       not (is_comb cv && rator cv = `Cexp_num`)
    then None else
    let res = MP (CONV_RULE (REWR_CONV cval_rep_def) th1) TRUTH in
    cval_store_result [cval_fn_name c] [c] [res]; Some(Cval_total res)
  with Failure _ -> None;;

let cval_trans_eq allow_pre eq_th tac_opt =
  let cls, mes = cval_strip_measures (cval_split_clauses eq_th) in
  let tac_opt =
    match tac_opt, mes with
      None, Some [i,n] ->
        Some(cval_trivial_wf_tac ORELSE
             cval_try_measures (cval_measures_from false [n] [[i]]))
    | None, Some locs ->
        Some(cval_trivial_wf_tac ORELSE
             cval_try_measures (cval_measures_from true (map snd locs)
                                  (map (fun (i,_) -> [i]) locs)))
    | _ -> tac_opt in
  if length(setify(map (cval_clause_head o concl) cls)) > 1
  then cval_trans_mutual allow_pre cls tac_opt else
  let eq_th = end_itlist CONJ cls in
  let cond_hyps = hyp eq_th in
  let eq_th = SPEC_ALL (!cval_oneline_hook (cval_adjust_def eq_th)) in
  cval_check_arg_tys eq_th;
  let l,r = dest_eq(concl eq_th) in
  let f,args = strip_comb l in
  if args = [] then cval_trans_const allow_pre eq_th else
  let fn_name = cval_fn_name f in
  cval_check_unused fn_name;
  let cv_f, (pat, assum) = cval_mk_assum (concl eq_th) in
  let hyps = [pat, assum] in
  let th0 = cval_rep_for hyps r in
  let th1 = CONV_RULE (cval_rep_hol_tm_conv (K(SYM eq_th))) th0 in
  let th1 = cval_discharge_conds cond_hyps th1 in
  (* The cv equation: the cv term with each from xi replaced by cv_xi. *)
  let cvs = map (fun n -> mk_var("cv_" ^ n, `:cval`)) (cval_distinct_names args) in
  let froms = map (fun v -> mk_comb(cval_from_for(type_of v), v)) args in
  let cv_rhs = subst (zip cvs froms) (cval_rep_cv_tm(concl th1)) in
  if exists (fun v -> vfree_in v cv_rhs) args then
    failwith ("cval_trans: " ^ fst(dest_const f) ^
              ": an argument occurs other than through its encoding");
  let cv_fv = mk_var(fn_name, type_of cv_f) in
  let cv_eq = mk_eq(list_mk_comb(cv_fv, cvs), subst [cv_fv,cv_f] cv_rhs) in
  let cv_def = cval_define fn_name cv_eq tac_opt in
  cval_code_add cv_def;
  cval_print_cv_defs [cv_def];
  let cv_c = mk_const(fn_name, []) in
  (* The rep theorem with cv_f the defined function. *)
  let th2 = INST [cv_c,cv_f] th1 in
  let fold = SYM(SPECL froms cv_def) in
  let th3 = CONV_RULE (cval_rep_cv_tm_conv
                         (fun t -> let l = lhs(concl fold) in
                                   if aconv t l then TRANS (ALPHA t l) fold
                                   else failwith "cval_trans: the cv function's \
                                                  equation does not fold")) th2 in
  let th4 = CONV_RULE (REWR_CONV cval_rep_def) th3 in
  let pre = cval_rep_pre(concl th3) in
  let recursive = vfree_in cv_c pre in
  if not recursive then
    if pre = `T` then
      let res = MP th4 TRUTH in
      (cval_store_result [fn_name] [f] [res]; Cval_total res)
    else match allow_pre with
      Some s ->
        let pname = hd(cval_pre_names s [f]) in
        cval_check_unused pname;
        let pdef = new_definition(mk_eq(list_mk_comb(cval_pre_var pname
                      (itlist (mk_fun_ty o type_of) args bool_ty), args), pre)) in
        let res = CONV_RULE (LAND_CONV (REWR_CONV (SYM(SPEC_ALL pdef)))) th4 in
        cval_store_result [fn_name] [f] [res];
        cval_print_pre_goal [f] pdef;
        Cval_partial(res, pdef)
    | None ->
        let pv = mk_var(cval_pre_name f, itlist (mk_fun_ty o type_of) args bool_ty) in
        cval_print_pre_failure [pv]
          (list_mk_forall(args, mk_imp(pre, list_mk_comb(pv, args)))) [args];
        failwith ("cval_trans: precondition generated; use cval_trans_pre:\n" ^
                  string_of_term pre)
  else
    let ty = itlist (mk_fun_ty o type_of) args bool_ty in
    match allow_pre with
      None ->
        let pname = cval_pre_name f in
        let pv = mk_var(pname, ty) in
        let rules_tm = cval_pre_rule pv l cv_c pre in
        let tot = try cval_pre_total_ind [pv] rules_tm [args]
                        (fun rules -> [cval_prove_pre_total pv rules args])
                  with Failure _ ->
                   (cval_print_pre_failure [pv] rules_tm [args];
                    failwith ("cval_trans: could not prove " ^ pname ^
                              " total; use cval_trans_pre")) in
        let res = hd(cval_pre_total_apply tot [args] [th4]) in
        cval_store_result [fn_name] [f] [res]; Cval_total res
    | Some s ->
        let pname = hd(cval_pre_names s [f]) in
        cval_check_unused pname;
        let rules,ind,cases =
          new_inductive_definition (cval_pre_rule (cval_pre_var pname ty) l cv_c pre) in
        let pre_c = repeat rator (rand(snd(strip_forall(concl rules)))) in
        let fts = hyp th4 in
        let goal = itlist (curry mk_imp) fts (list_mk_forall(args,
                     mk_imp(list_mk_comb(pre_c,args), rand(concl th4)))) in
        let res = prove(goal,
          REPEAT DISCH_TAC THEN MATCH_MP_TAC ind THEN
          REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC th4 THEN ASM_REWRITE_TAC[]) in
        let res = SPEC_ALL(funpow (length fts) UNDISCH res) in
        let cases = cval_pre_cases cases [args] in
        cval_store_result [fn_name] [f] [res];
        cval_print_pre_goal [f] cases;
        Cval_partial(res, cases);;

(* HOL4's cv_trans_no_loop: a translation that needs an untranslated         *)
(* constant prints where it stopped (the innermost ten terms of the stack)   *)
(* and fails naming the constant.                                            *)
let cval_trans_no_loop allow_pre th tac_opt =
  try cval_trans_eq allow_pre th tac_opt
  with Cval_needs_translation(stack, tm) ->
    let target_c = cval_clause_head(concl(hd(CONJUNCTS th))) in
    let needs_c = fst(strip_comb tm) in
    let shown = rev(fst(chop_list (min 10 (length stack + 1)) (tm :: stack))) in
    let last_index = length shown - 1 in
    if stack <> [] then
      do_list (fun (i, t) ->
          cval_indent_print_term Cval_silent
            ((if i = last_index then "Translation failed at:"
              else "Translation failed inside:") ^ "\n\n") "\n\n" t)
        (zip (0--last_index) shown);
    cval_print Cval_silent ("Translation of " ^ string_of_term target_c ^ " needs " ^
                  string_of_term needs_c ^ " : " ^
                  string_of_type (type_of needs_c) ^ ".\nStopping.\n");
    failwith ("Unable to translate " ^ string_of_term needs_c);;

(* The user interface (HOL4's cv_trans, cv_trans_pre, cv_trans_rec,          *)
(* cv_trans_pre_rec): the rep theorem, or the cases theorem of the           *)
(* precondition, named by pre_name ("" for the default cval_pre_<f>).        *)
let cval_trans th =
  match cval_trans_no_loop None th None with
    Cval_total th -> th | Cval_partial(th,_) -> th;;

let cval_trans_rec th tac =
  match cval_trans_no_loop None th (Some tac) with
    Cval_total th -> th | Cval_partial(th,_) -> th;;

let cval_trans_pre pre_name th =
  match cval_trans_no_loop (Some pre_name) th None with
    Cval_partial(_,pre) -> pre
  | Cval_total _ -> failwith "cval_trans_pre: no precondition; use cval_trans";;

let cval_trans_pre_rec pre_name th tac =
  match cval_trans_no_loop (Some pre_name) th (Some tac) with
    Cval_partial(_,pre) -> pre
  | Cval_total _ -> failwith "cval_trans_pre_rec: no precondition";;

(* ------------------------------------------------------------------------- *)
(* Translation with the constants used translated first (HOL4's              *)
(* cv_auto_trans): a constant's definition is the theorem of                 *)
(* cval_auto_defs, of the_specifications (new_recursive_definition and       *)
(* new_specification; searched before the_definitions, which also holds     *)
(* new_specification's underlying definitions) or of the_definitions        *)
(* (define and new_definition) of which a clause defines it.                 *)
(* ------------------------------------------------------------------------- *)

let cval_auto_defs = ref ([] : thm list);;

let cval_definition_of c =
  let name = fst(dest_const c) in
  let defines th =
    exists (fun cl ->
              let cl = snd(strip_forall cl) in
              is_eq cl &&
              (let h = fst(strip_comb(lhs cl)) in
               is_const h && fst(dest_const h) = name))
           (conjuncts(concl th)) in
  try find defines (!cval_auto_defs @ map snd !the_specifications @
                    !the_definitions)
  with Failure _ -> failwith ("cval_auto_trans: no definition of " ^ name ^
                              "; add one to cval_auto_defs or translate it");;

(* HOL4's find_inst_def_for: the definition of c instantiated at the types  *)
(* of the use needs_c whose instances mention word types (word, cart and   *)
(* the numeral types tybit0, tybit1; HOL4's fcp cart, bit0, bit1), matched  *)
(* against a clause of needs_c's own.                                        *)
let cval_inst_def_for needs_c def =
  let rec contains_words ty =
    not (is_vartype ty) &&
    (let n, args = dest_type ty in
     mem n ["word"; "cart"; "tybit0"; "tybit1"] || exists contains_words args) in
  cval_print Cval_verbose "Recursively calling `cval_auto_trans` on definition:\n";
  cval_indent_print_thm Cval_verbose "\n" "\n\n" def;
  let name = fst(dest_const needs_c) in
  let gen_c = find (fun c -> is_const c && fst(dest_const c) = name)
                (mapfilter cval_clause_head (conjuncts(concl def))) in
  let i = type_match (type_of gen_c) (type_of needs_c) [] in
  INST_TYPE (filter (contains_words o fst) i) def;;

(* HOL4's inst_ho_args: when tm = c a1 .. an needs a translation and some ai *)
(* are functions, c's one-line definition is specialised to them: the        *)
(* instance c a1 .. an (its remaining free variables as arguments) becomes a *)
(* new constant cval_ho_<name>, defined by the abbreviation (Abbr) and by    *)
(* the specialised equation with the instances folded (Def). Otherwise the   *)
(* definition is translated as it is.                                        *)
type cval_task = Cval_def of thm | Cval_abbr of thm;;

let cval_ho_name tm =
  let clean s = implode(map (fun ch ->
    if ("a" <= ch && ch <= "z") || ("A" <= ch && ch <= "Z") ||
       ("0" <= ch && ch <= "9") || ch = "_" then ch else "_") (explode s)) in
  let rec parts tm =
    if is_numeral tm then [string_of_term tm]
    else if is_var tm then []
    else if is_abs tm then "lam" :: parts(body tm)
    else if is_comb tm then parts(rator tm) @ parts(rand tm)
    else [clean(fst(dest_const tm))] in
  let s = String.concat "_" (parts tm) in
  let s = "cval_ho_" ^ (if String.length s > 30 then String.sub s 0 30 else s) in
  let used n = can get_const_type n in
  if not (used s) then s else
  let rec loop i = let n = s ^ "_" ^ string_of_int i in
                   if used n then loop (i + 1) else n in
  loop 1;;

let cval_inst_ho_args tm new_def =
  try
    let rename pre t = map (fun v -> mk_var(pre ^ fst(dest_var v), type_of v), v)
                           (frees t) in
    let tm = subst (rename "y_" tm) tm in
    let def = SPEC_ALL(!cval_oneline_hook new_def) in
    let def = INST (rename "x_" (concl def)) def in
    let _,_,tyi = term_match [] (lhs(concl def)) tm in
    let inst_def = INST_TYPE tyi def in
    let args1 = snd(strip_comb(lhs(concl inst_def))) in
    let args2 = snd(strip_comb tm) in
    let ys = filter (fun (x,y) -> can dest_fun_ty (type_of y)) (zip args1 args2) in
    if ys = [] then fail() else
    let subst_def = INST (map (fun (x,y) -> y,x) ys) inst_def in
    let l = lhs(concl subst_def) in
    let args = frees l in
    let name = cval_ho_name tm in
    let f = mk_var(name, type_of(list_mk_abs(args, l))) in
    let abbrev_def = new_definition(mk_eq(list_mk_comb(f, args), l)) in
    let final_def = CONV_RULE (DEPTH_CONV GEN_BETA_CONV)
                      (PURE_REWRITE_RULE [GSYM abbrev_def] subst_def) in
    [Cval_def final_def; Cval_abbr (SPEC_ALL abbrev_def)]
  with Failure _ -> [Cval_def new_def];;

let cval_task_heads tasks =
  itlist (fun t acc -> match t with
            Cval_def th -> map (fun c -> fst(dest_const(cval_clause_head c)))
                               (conjuncts(concl th)) @ acc
          | Cval_abbr _ -> acc) tasks [];;

(* HOL4's check_for_dups: tm's constant is already being translated. *)
let cval_check_for_dups tm tasks =
  let c = fst(dest_const(repeat rator tm)) in
  let rec prefix l = match l with
      [] -> None
    | x::xs -> if x = c then Some [x]
               else match prefix xs with None -> None | Some p -> Some(x::p) in
  match prefix (cval_task_heads tasks) with
    None -> ()
  | Some pre ->
      cval_print Cval_silent "cval_auto_trans encountered a loop in its worklist:\n\n";
      cval_print Cval_silent ("   " ^ String.concat "\n-> " (c :: pre) ^ "\n\n");
      failwith ("cval_auto_trans: " ^ c ^ " needs itself translated first " ^
                "(the worklist would loop)");;

type cval_step = Cval_done of cval_result | Cval_needs of term;;

(* seen: the terms already found untranslated in this run. One found again  *)
(* after its definition was translated is a use that translation does not   *)
(* cover (e.g. a function-valued result applied to further arguments).      *)
let rec cval_trans_loop_seen seen allow_pre tac_opt tasks =
  let cval_trans_loop = cval_trans_loop_seen seen in
  match tasks with
    [] -> failwith "cval_trans_loop: nothing to do"
  | Cval_abbr th :: rest ->
      let tm = lhs(concl th) in
      let th1 = cval_rep_for [] tm in
      let th2 = CONV_RULE (cval_rep_hol_tm_conv (REWR_CONV th) THENC
                           REWR_CONV cval_rep_def) th1 in
      let th3 = if fst(dest_imp(concl th2)) = `T` then MP th2 TRUTH else th2 in
      cval_rep_add (fst(dest_const(fst(strip_comb tm))) ^ "_ho") th3;
      cval_trans_loop allow_pre tac_opt rest
  | Cval_def def :: rest ->
      cval_print Cval_quiet ("Starting translation of " ^
        String.concat ", " (itlist insert (cval_task_heads [Cval_def def]) []) ^ ".\n");
      let res =
        try Cval_done(if rest = [] then cval_trans_eq allow_pre def tac_opt
                      else match cval_trans_simple_constant def with
                             Some r -> r
                           | None -> cval_trans_eq None def None)
        with Cval_needs_translation(_, tm) -> Cval_needs tm in
      match res with
        Cval_done r -> if rest = [] then r else cval_trans_loop allow_pre tac_opt rest
      | Cval_needs tm ->
          let c = repeat rator tm in
          if not (is_const c) then
            failwith ("cval_auto_trans: cannot translate " ^ string_of_term tm);
          if exists (aconv tm) !seen then
            failwith ("cval_auto_trans: " ^ string_of_term tm ^
                      " is untranslated after " ^ fst(dest_const c) ^
                      " was translated: its translation does not cover this use");
          seen := tm :: !seen;
          cval_check_for_dups tm rest;
          let new_tasks =
            cval_inst_ho_args tm (cval_inst_def_for c (cval_definition_of c)) in
          cval_trans_loop allow_pre tac_opt (new_tasks @ tasks);;

let cval_trans_loop allow_pre tac_opt tasks =
  cval_trans_loop_seen (ref []) allow_pre tac_opt tasks;;

let cval_auto_trans_gen allow_pre th =
  cval_trans_loop allow_pre None [Cval_def th];;

let cval_auto_trans_rec th tac =
  match cval_trans_loop None (Some tac) [Cval_def th] with
    Cval_total th -> th | Cval_partial(th,_) -> th;;

let cval_auto_trans_pre_rec pre_name th tac =
  match cval_trans_loop (Some pre_name) (Some tac) [Cval_def th] with
    Cval_partial(_,pre) -> pre
  | Cval_total _ -> failwith "cval_auto_trans_pre_rec: no precondition";;

let cval_auto_trans th =
  match cval_auto_trans_gen None th with
    Cval_total th -> th | Cval_partial(th,_) -> th;;

let cval_auto_trans_pre pre_name th =
  match cval_auto_trans_gen (Some pre_name) th with
    Cval_partial(_,pre) -> pre
  | Cval_total _ -> failwith "cval_auto_trans_pre: no precondition; use cval_auto_trans";;

(* ------------------------------------------------------------------------- *)
(* Evaluation.                                                               *)
(*                                                                           *)
(* cval_eval tm, tm closed: tm is translated, its :cval term computed by     *)
(* Kernel.compute, and to (literal) evaluated by cval_to_eval_conv (the      *)
(* to-equations in cval_compset, candle/cval/cval_type.ml).                  *)
(* ------------------------------------------------------------------------- *)

let cval_from_eval_conv () =
  let step = REWRITE_CONV (!cval_from_clauses @ [INT_NEG_NEG; NUM_OF_INT_OF_NUM])
             THENC INT_REDUCE_CONV THENC REWRITE_CONV[] THENC
             NUM_REDUCE_CONV in
  step THENC step;;

(* ------------------------------------------------------------------------- *)
(* Evaluation by patterns (HOL4's cv_eval_pat). The result is                *)
(* |- pre ==> tm = v, without the antecedent when pre is T, where v is:      *)
(*   Cval_raw          to (lit), the to-function applied to the literal;     *)
(*   Cval_eval conv    conv applied to to (lit);                             *)
(*   Cval_name s       a new constant s, defined as the value, whose         *)
(*                     encoding is the literal: cval_fn_s is defined with    *)
(*                     the literal as its body and s is registered with it;  *)
(*   Cval_tuple ps     a tuple, its components by ps;                        *)
(*   Cval_some p       SOME of a value by p.                                 *)
(* ------------------------------------------------------------------------- *)

type cval_pat =
    Cval_raw
  | Cval_eval of conv
  | Cval_name of string
  | Cval_tuple of cval_pat list
  | Cval_some of cval_pat;;

let rec cval_remove_t_imp th =
  let c = concl th in
  if is_imp c && fst(dest_imp c) = `T` then cval_remove_t_imp (MP th TRUTH)
  else th;;

let cval_eval_pat pat tm =
  if frees tm <> [] then failwith "cval_eval_pat: the term is not closed" else
  let th = cval_rep_for [] tm in
  let ty = type_of tm in
  cval_print Cval_verbose "Translating input to a cv term.\n";
  let fth = cval_from_to_for ty in
  let t = rand(concl fth) in
  cval_print Cval_verbose "Looking for relevant cv code equations.\n";
  let cv_eqs = cval_eqs_for (cval_rep_cv_tm(concl th)) in
  cval_print Cval_verbose ("Found " ^ string_of_int (length cv_eqs) ^
                           " cv code equations to use.\n");
  let cv_conv = compute cv_eqs in
  let rep_eval th =
    let c = concl th in
    MP (MP (ISPECL [cval_rep_pre c; cval_rep_cv_tm c; cval_rep_from c; t;
                    cval_rep_hol_tm c] CVAL_REP_EVAL) th) fth in
  let simple_raw () =
    let th3 = UNDISCH (rep_eval th) in
    cval_print Cval_verbose "Calling compute.\n";
    let th4 = CONV_RULE (RAND_CONV (RAND_CONV cv_conv)) th3 in
    cval_remove_t_imp (DISCH_ALL th4) in
  match pat with
    Cval_raw -> simple_raw ()
  | Cval_eval conv ->
      let th = UNDISCH_ALL (simple_raw ()) in
      cval_print Cval_verbose "Using the conversion to convert from cv to original types.\n";
      cval_remove_t_imp (DISCH_ALL (CONV_RULE (RAND_CONV conv) th))
  | _ ->
  cval_print Cval_verbose "Calling compute.\n";
  let th0 = UNDISCH (CONV_RULE (cval_rep_cv_tm_conv cv_conv THENC
                                REWR_CONV cval_rep_def) th) in
  cval_print Cval_verbose "Abbreviating result.\n";
  let abbrev_defs = ref ([] : (string * thm) list) in
  let rec make_abbrevs pat th =
    match pat with
      Cval_raw | Cval_eval _ -> th
    | Cval_name name ->
        let tm1, tm2 = dest_eq(concl th) in
        let fname = "cval_fn_" ^ name in
        cval_check_unused fname;
        cval_check_unused name;
        let x = mk_var("x", `:cval`) in
        let cv_def = new_definition(mk_eq(mk_comb(mk_var(fname, `:cval->cval`), x),
                                          tm2)) in
        cval_code_add cv_def;
        let th1 = CONV_RULE (RAND_CONV (K(SYM(SPEC `Cexp_num 0` cv_def)))) th in
        let tm3 = rand tm1 in
        let abbrev_def = new_definition(mk_eq(mk_var(name, type_of tm3), tm3)) in
        abbrev_defs := (name, abbrev_def) :: !abbrev_defs;
        let th2 = CONV_RULE (LAND_CONV (RAND_CONV (K(SYM abbrev_def)))) th1 in
        cval_rep_add fname (cval_remove_t_imp (DISCH_ALL th2));
        th1
    | Cval_tuple [] -> failwith "cval_eval_pat: empty tuple"
    | Cval_tuple [p] -> make_abbrevs p th
    | Cval_tuple (p::ps) ->
        let th0 = MATCH_MP CVAL_FROM_PAIR_EQ_IMP th in
        let th1 = make_abbrevs p (CONJUNCT1 th0) in
        let th2 = make_abbrevs (Cval_tuple ps) (CONJUNCT2 th0) in
        let l1, y1 = dest_eq(concl th1) and l2, y2 = dest_eq(concl th2) in
        MP (ISPECL [rator l1; rator l2; rand(rand l1); y1; y2]
                   CVAL_IMP_FROM_PAIR_EQ) (CONJ th1 th2)
    | Cval_some p ->
        let th0 = MATCH_MP CVAL_FROM_OPTION_EQ_IMP th in
        let th1 = make_abbrevs p (CONJUNCT1 th0) in
        let l1, y1 = dest_eq(concl th1) in
        MP (ISPECL [rator l1; rand(rand l1); y1] CVAL_IMP_FROM_OPTION_EQ)
           (CONJ th1 (CONJUNCT2 th0)) in
  let th1 = make_abbrevs pat th0 in
  let th2 = CONV_RULE (REWR_CONV (GSYM cval_rep_def)) (DISCH `T` th1) in
  let th4 = MP (rep_eval th2) TRUTH in
  let rec use_abbrevs pat th =
    match pat with
      Cval_raw -> th
    | Cval_eval conv -> CONV_RULE (RAND_CONV (TRY_CONV conv)) th
    | Cval_name name -> SYM(assoc name !abbrev_defs)
    | Cval_tuple [] -> failwith "cval_eval_pat: empty tuple"
    | Cval_tuple [p] -> use_abbrevs p th
    | Cval_tuple (p::ps) ->
        let th0 = MATCH_MP CVAL_TO_PAIR_IMP th in
        let th1 = use_abbrevs p (CONJUNCT1 th0) in
        let th2 = use_abbrevs (Cval_tuple ps) (CONJUNCT2 th0) in
        MATCH_MP CVAL_IMP_TO_PAIR (CONJ th1 th2)
    | Cval_some p ->
        let th0 = MATCH_MP CVAL_TO_OPTION_IMP th in
        let th1 = use_abbrevs p (CONJUNCT1 th0) in
        MATCH_MP CVAL_IMP_TO_OPTION (CONJ th1 (CONJUNCT2 th0)) in
  cval_remove_t_imp (DISCH_ALL (use_abbrevs pat th4));;

let cval_eval_raw tm = cval_eval_pat Cval_raw tm;;

(* HOL4's cv_eval: |- pre ==> tm = v, without the antecedent when pre is T;  *)
(* the precondition is left to the user.                                     *)
let cval_eval tm = cval_eval_pat (Cval_eval cval_to_eval_conv) tm;;

(* ------------------------------------------------------------------------- *)
(* HOL4's cv_trans_deep_embedding: for a constant c = r whose value is data, *)
(* cval_fn_c x = from c is defined and its right side evaluated by conv to a *)
(* literal (the compute equation); c is represented by cval_fn_c (Cexp_num 0). *)
(* ------------------------------------------------------------------------- *)

let cval_trans_deep_embedding eval_conv th =
  let top_lhs = lhs(concl th) in
  let fname = cval_fn_name top_lhs in
  cval_check_unused fname;
  let x = mk_var("x", `:cval`) in
  let from_rhs = mk_comb(cval_from_for(type_of top_lhs), top_lhs) in
  let defn = SPEC_ALL(new_definition(mk_eq(mk_comb(mk_var(fname, `:cval->cval`), x),
                                           from_rhs))) in
  let cv_thm = CONV_RULE (RAND_CONV (RAND_CONV (REWR_CONV th) THENC eval_conv))
                         defn in
  cval_code_add cv_thm;
  cval_rep_add fname (SYM(INST [`Cexp_num 0`, x] defn));;
