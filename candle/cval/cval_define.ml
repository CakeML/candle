(* ========================================================================= *)
(* The cval translator, part 1b: defining functions over :cval.              *)
(*                                                                           *)
(* cval_define name tm defines a function by equations over :cval whose      *)
(* conditionals are Cexp_if, as the kernel's compute equations need them.    *)
(* HOL Light's recursion package reads the guards of recursive calls from    *)
(* COND, so the equations are stated with COND (CVAL_IF), defined with       *)
(* pure_prove_recursive_function_exists and new_specification, and the       *)
(* Cexp_if form is derived back. A well-foundedness condition left by the    *)
(* package is proved by cval_trivial_wf_tac when every recursive call is a   *)
(* tail call, else by cval_termination_tac with                              *)
(* measures built from cval_sum_size, the size that counts a number as its   *)
(* value, or by a tactic the caller gives.                                   *)
(*                                                                           *)
(* Adapted from HOL4's cv_transLib.sml (define_cv_function, make_measures,   *)
(* cv_termination_tac) and cv_repScript.sml (cv_termination_simp)            *)
(* (src/num/theories/cv_compute/automation, BSD licence).                    *)
(* ========================================================================= *)

needs "candle/cval/cval_base.ml";;

let CVAL_LESS_FST = prove
 (`!m v. cval_c2b (Cexp_less (Cexp_num m) (Cexp_fst v)) <=>
         ?k z. v = Cexp_pair (Cexp_num k) z /\ m < k`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN (REPEAT_TCL CHOOSE_THEN SUBST1_TAC) (SPEC `v:cval` CVAL_CASES) THEN
  W(fun (_,w) -> MAP_EVERY (fun v -> DISJ_CASES_THEN
                   (REPEAT_TCL CHOOSE_THEN SUBST1_TAC) (SPEC v CVAL_CASES))
                 (filter (fun v -> type_of v = `:cval`) (frees w))) THEN
  REWRITE_TAC[cexp_fst_def; CVAL_LESS; CVAL_C2B_B2C; CVAL_C2B; CVAL_INJ;
              CVAL_DISTINCT; LT] THEN
  MESON_TAC[]);;

(* HOL4's cv_termination_simp. The comparisons with a numeral are stated for *)
(* the nonzero numerals, NUMERAL (BIT0 n) and NUMERAL (BIT1 n) in HOL Light. *)
let CVAL_TERMINATION_SIMP = prove
 (`(!v. cval_c2b (Cexp_ispair v) <=> ?x y. v = Cexp_pair x y) /\
   (!v. cval_c2b (Cexp_less (Cexp_num 0) v) <=> ?k. v = Cexp_num (SUC k)) /\
   (!n v. cval_c2b (Cexp_less (Cexp_num (NUMERAL (BIT1 n))) (Cexp_fst v)) <=>
          ?k z. v = Cexp_pair (Cexp_num k) z /\ NUMERAL (BIT1 n) < k) /\
   (!n v. cval_c2b (Cexp_less (Cexp_num (NUMERAL (BIT0 n))) (Cexp_fst v)) <=>
          ?k z. v = Cexp_pair (Cexp_num k) z /\ NUMERAL (BIT0 n) < k) /\
   (!v x y. Cexp_fst v = Cexp_pair x y <=> ?z. v = Cexp_pair (Cexp_pair x y) z) /\
   (!v x y. Cexp_snd v = Cexp_pair x y <=> ?z. v = Cexp_pair z (Cexp_pair x y)) /\
   (!v k. Cexp_fst v = Cexp_num (SUC k) <=>
          ?z. v = Cexp_pair (Cexp_num (SUC k)) z) /\
   (!v k. Cexp_snd v = Cexp_num (SUC k) <=>
          ?z. v = Cexp_pair z (Cexp_num (SUC k)))`,
  REWRITE_TAC[CVAL_LESS_FST] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `v:cval` CVAL_CASES) THEN
  REWRITE_TAC[cexp_ispair_def; cexp_fst_def; cexp_snd_def; CVAL_C2B;
              CVAL_LESS_NUM_0; CVAL_INJ; CVAL_DISTINCT; NOT_SUC] THEN
  MESON_TAC[NOT_SUC]);;

let CVAL_SUM_SIZE_CLAUSES = prove
 (`(!n. cval_sum_size (Cexp_num n) = n) /\
   (!p q. cval_sum_size (Cexp_pair p q) =
          1 + cval_sum_size p + cval_sum_size q) /\
   (!v. cval_sum_size (Cexp_fst v) <= cval_sum_size v) /\
   (!v. cval_sum_size (Cexp_snd v) <= cval_sum_size v) /\
   (!v w. cval_sum_size (Cexp_sub v w) <= cval_sum_size v) /\
   (!v w. cval_sum_size (Cexp_div v w) <= cval_sum_size v)`,
  REWRITE_TAC[cval_sum_size_def] THEN REPEAT CONJ_TAC THEN GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `v:cval` CVAL_CASES) THEN
  REWRITE_TAC[cexp_fst_def; cexp_snd_def; cval_sum_size_def] THEN
  TRY(GEN_TAC THEN STRUCT_CASES_TAC(SPEC `w:cval` CVAL_CASES)) THEN
  REWRITE_TAC[cexp_sub_def; cexp_div_def; cval_sum_size_def; DIV_LE] THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Projections (HOL4's cv_proj): a path of Cexp_fst (T) and Cexp_snd (F).    *)
(* ------------------------------------------------------------------------- *)

let cval_proj_def = new_recursive_definition list_RECURSION
  `(cval_proj [] v = v) /\
   (cval_proj (CONS b xs) v =
      if b then Cexp_fst (cval_proj xs v) else Cexp_snd (cval_proj xs v))`;;

let is_cval_proj tm =
  match tm with
    Comb(Comb(Const("cval_proj",_),_),_) -> true
  | _ -> false;;

let dest_cval_proj tm =
  if is_cval_proj tm then rand(rator tm), rand tm
  else failwith "dest_cval_proj";;

let CVAL_PROJ = prove
 (`(!v. cval_proj [] v = v) /\
   (!xs v. cval_proj (CONS T xs) v = Cexp_fst (cval_proj xs v)) /\
   (!xs v. cval_proj (CONS F xs) v = Cexp_snd (cval_proj xs v))`,
  REWRITE_TAC[cval_proj_def]);;

let CVAL_PROJ_LESS_EQ = prove
 (`!v xs. cval_sum_size (cval_proj xs v) <= cval_sum_size v`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[cval_proj_def; LE_REFL] THEN
  MATCH_MP_TAC LE_TRANS THEN FIRST_ASSUM(fun th -> EXISTS_TAC(lhand(concl th))) THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[CVAL_SUM_SIZE_CLAUSES]);;

let TO_CVAL_PROJ = prove
 (`(!v. Cexp_fst v = cval_proj [T] v) /\
   (!v. Cexp_snd v = cval_proj [F] v) /\
   (!xs ys v. cval_proj xs (cval_proj ys v) = cval_proj (APPEND xs ys) v)`,
  REWRITE_TAC[CVAL_PROJ] THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[cval_proj_def; APPEND]);;

(* ------------------------------------------------------------------------- *)
(* HOL4's cv_termination_tac: simplify the guards into shapes of the         *)
(* arguments and substitute them (reducing ground numeral arithmetic and     *)
(* rewriting with the assumptions, as gvs does), express the remaining       *)
(* Cexp_fst/Cexp_snd of variables as projections, add that a projection is   *)
(* no larger than its argument, and finish by arithmetic.                    *)
(* ------------------------------------------------------------------------- *)

let CVAL_COND_SUC0 = prove
 (`!b. ((if b then SUC 0 else 0) = 0 <=> ~b)`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[NOT_SUC]);;

let CVAL_TERMINATION_TAC =
  let ths = [CVAL_TERMINATION_SIMP; cexp_add_def; cexp_sub_def; cexp_mul_def;
             cexp_div_def; cexp_mod_def; cexp_less_def; cexp_fst_def;
             cexp_snd_def; cexp_ispair_def; cexp_eq_def; cexp_if_def;
             cval_c2n_def; CVAL_C2B; CVAL_COND_SUC0; CVAL_INJ; CVAL_DISTINCT;
             cval_sum_size_def; FST; SND; MEASURE] in
  let subst_tac =
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o
      check (fun th -> is_eq(concl th) && is_var(lhs(concl th)) &&
                       not(vfree_in (lhs(concl th)) (rhs(concl th)))))) in
  let gvs =
    POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
                   (fun l -> if l = [] then [TRUTH] else l)) THEN
    REWRITE_TAC ths THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC ths THEN REPEAT STRIP_TAC THEN subst_tac THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV in
  let proj_facts (asl, w) =
    let tms = itlist (fun (_,th) -> union (find_terms is_cval_proj (concl th)))
                     asl (find_terms is_cval_proj w) in
    MAP_EVERY (fun t -> let xs, v = dest_cval_proj t in
                        ASSUME_TAC(SPECL [v; xs] CVAL_PROJ_LESS_EQ))
              tms (asl, w) in
  let rec rounds n =
    if n = 0 then ALL_TAC else TRY(CHANGED_TAC gvs THEN rounds (n - 1)) in
  REPEAT STRIP_TAC THEN gvs THEN rounds 5 THEN
  REWRITE_TAC[TO_CVAL_PROJ; APPEND] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[TO_CVAL_PROJ; APPEND]) THEN proj_facts THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RDIV_LT_EQ]) THEN
  ASM_ARITH_TAC;;

(* Measures (HOL4's make_measures): the size of one argument of each        *)
(* function, chosen for function i among (el i choicess). A merged mutual   *)
(* recursion's first argument selects function i of arity (el i arities)    *)
(* when it is Cexp_num i, the last otherwise; its measures choose one       *)
(* argument for each function (HOL4 combines them over a sum type).         *)
let cval_measures_from sel_arg arities choicess =
  let nargs = (if sel_arg then 1 else 0) + itlist max arities 0 in
  let gv = mk_var("cval_input",
                  end_itlist (fun a b -> mk_type("prod",[a;b]))
                             (replicate `:cval` nargs)) in
  let rec access i n tm =
    if n = 1 then tm
    else if i = 0 then mk_icomb(mk_const("FST",[]), tm)
    else access (i - 1) (n - 1) (mk_icomb(mk_const("SND",[]), tm)) in
  let size i = mk_comb(`cval_sum_size`, access i nargs gv) in
  let first = if sel_arg then 1 else 0 in
  let choices is = map (fun i -> first + i) is in
  let rec product l = match l with
      [] -> [[]]
    | c::cs -> let rest = product cs in
               flat(map (fun x -> map (fun r -> x :: r) rest) c) in
  let measure is =
    let rec cases i l = match l with
        [s] -> s
      | s::t -> mk_cond(mk_eq(access 0 nargs gv,
                              mk_comb(`Cexp_num`, mk_small_numeral i)),
                        s, cases (i + 1) t)
      | [] -> `0` in
    mk_abs(gv, cases 0 (map size is)) in
  map measure (product (map choices choicess));;

let cval_measures_mutual_gen sel_arg arities =
  cval_measures_from sel_arg arities (map (fun a -> 0--(a - 1)) arities);;

let cval_measures nargs = cval_measures_mutual_gen false [nargs];;
let cval_measures_mutual arities = cval_measures_mutual_gen true arities;;

let cval_try_measures ms =
  let try_measure m =
    EXISTS_TAC(mk_icomb(`MEASURE:(A->num)->A->A->bool`, m)) THEN
    REWRITE_TAC[WF_MEASURE] THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN CVAL_TERMINATION_TAC THEN NO_TAC in
  FIRST (map try_measure ms);;

let cval_termination_tac nargs = cval_try_measures (cval_measures nargs);;
let cval_termination_tac_mutual arities =
  cval_try_measures (cval_measures_mutual arities);;

(* When every recursive call is a tail call the remaining condition holds of *)
(* the empty relation (as define.ml's GUESS_ORDERING_TAC).                   *)
let cval_trivial_wf_tac (asl,w) =
  let ty = fst(dest_fun_ty(type_of(fst(dest_exists w)))) in
  (EXISTS_TAC(inst [ty,`:A`] `\x:A y:A. F`) THEN
   REWRITE_TAC[WF_FALSE] THEN NO_TAC) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* cval_define name tm tac_opt: tm is a conjunction of equations             *)
(* f x1 .. xn = e over :cval, f a variable named name (or the only one).     *)
(* ------------------------------------------------------------------------- *)

let cval_define_tm_of =
  let rw = GEN_REWRITE_CONV TOP_DEPTH_CONV [CVAL_IF] in
  fun tm -> rhs(concl(rw tm));;

let cval_define name tm tac_opt =
  let clauses = conjuncts tm in
  let f = repeat rator (lhs(snd(strip_forall(hd clauses)))) in
  let nargs = length(snd(strip_comb(lhs(snd(strip_forall(hd clauses)))))) in
  let cond_tm = list_mk_conj
    (map (fun c -> let vs,e = strip_forall c in
                   let l,r = dest_eq e in
                   let vs = if vs = [] then snd(strip_comb l) else vs in
                   list_mk_forall(vs, mk_eq(l, cval_define_tm_of r)))
         clauses) in
  let etm = mk_exists(f, cond_tm) in
  let th1 = pure_prove_recursive_function_exists etm in
  let th1 =
    match hyp th1 with
      [] -> th1
    | [w] -> let tac = match tac_opt with
                         Some t -> t
                       | None -> cval_trivial_wf_tac ORELSE
                                 cval_termination_tac nargs in
             PROVE_HYP (prove(w, tac)) th1
    | _ -> failwith "cval_define: unexpected hypotheses" in
  let th2 = new_specification [name] th1 in
  let th3 = PURE_REWRITE_RULE [GSYM CVAL_IF] th2 in
  th3;;
