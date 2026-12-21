(* ========================================================================= *)
(* The cval translator, part 2: encoding values of HOL types as :cval.       *)
(*                                                                           *)
(* A type is encoded by a "from" function into :cval with a "to" function    *)
(* back: cval_from_to f t says that t undoes f. This file defines them for   *)
(* 1, bool, num, char, int, option, pairs, sums and lists, and keeps the     *)
(* database cval_from_to_for reads and the compset that decodes (evaluates   *)
(* to-functions on literals); datatypes are added by                         *)
(* candle/cval/cval_datatype.ml.                                             *)
(*                                                                           *)
(* Adapted from HOL4's cv_typeScript.sml, cv_typeLib.sml and cv_memLib.sml   *)
(* (src/num/theories/cv_compute/automation, BSD licence).                    *)
(* ========================================================================= *)

needs "candle/cval/cval_base.ml";;

let cval_from_to_def = new_definition
  `cval_from_to (f:A->cval) (t:cval->A) <=> !x. t (f x) = x`;;

(* ------------------------------------------------------------------------- *)
(* 1, bool, num.                                                             *)
(* ------------------------------------------------------------------------- *)

let cval_from_unit_def = new_definition
  `cval_from_unit (u:1) = Cexp_num 0`;;

let cval_to_unit_def = new_definition
  `cval_to_unit (v:cval) = one`;;

let CVAL_FROM_TO_UNIT = prove
 (`cval_from_to cval_from_unit cval_to_unit`,
  REWRITE_TAC[cval_from_to_def; cval_to_unit_def] THEN MESON_TAC[one]);;

let CVAL_FROM_TO_BOOL = prove
 (`cval_from_to cval_b2c cval_c2b`,
  REWRITE_TAC[cval_from_to_def; CVAL_B2C]);;

let CVAL_FROM_TO_NUM = prove
 (`cval_from_to Cexp_num cval_c2n`,
  REWRITE_TAC[cval_from_to_def; cval_c2n_def]);;

(* ------------------------------------------------------------------------- *)
(* char: its code, the first argument of ASCII the most significant bit, as  *)
(* in dest_char (lists.ml).                                                  *)
(* ------------------------------------------------------------------------- *)

let cval_char_code_def = define
  `cval_char_code (ASCII b7 b6 b5 b4 b3 b2 b1 b0) =
     (if b7 then 128 else 0) + (if b6 then 64 else 0) +
     (if b5 then 32 else 0) + (if b4 then 16 else 0) +
     (if b3 then 8 else 0) + (if b2 then 4 else 0) +
     (if b1 then 2 else 0) + (if b0 then 1 else 0)`;;

let cval_from_char_def = new_definition
  `cval_from_char c = Cexp_num (cval_char_code c)`;;

let cval_to_char_def = new_definition
  `cval_to_char v =
     let n = cval_c2n v in
     ASCII (ODD (n DIV 128)) (ODD (n DIV 64)) (ODD (n DIV 32))
           (ODD (n DIV 16)) (ODD (n DIV 8)) (ODD (n DIV 4))
           (ODD (n DIV 2)) (ODD n)`;;

let CVAL_FROM_TO_CHAR = prove
 (`cval_from_to cval_from_char cval_to_char`,
  REWRITE_TAC[cval_from_to_def; cval_from_char_def; cval_to_char_def;
              cval_c2n_def; LET_DEF; LET_END_DEF] THEN
  MATCH_MP_TAC char_INDUCT THEN REWRITE_TAC[cval_char_code_def] THEN
  REPEAT GEN_TAC THEN
  MAP_EVERY BOOL_CASES_TAC
   [`a0:bool`; `a1:bool`; `a2:bool`; `a3:bool`;
    `a4:bool`; `a5:bool`; `a6:bool`; `a7:bool`] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* int: a non-negative integer as its number, -n (n > 0) as (n, 0).          *)
(* ------------------------------------------------------------------------- *)

let cval_from_int_def = new_definition
  `cval_from_int (i:int) =
     if i < &0 then Cexp_pair (Cexp_num (num_of_int (--i))) (Cexp_num 0)
     else Cexp_num (num_of_int i)`;;

let cval_to_int_def = define
  `(cval_to_int (Cexp_num n) = &n:int) /\
   (cval_to_int (Cexp_pair x y) = --(&(cval_c2n x)))`;;

let CVAL_FROM_TO_INT = prove
 (`cval_from_to cval_from_int cval_to_int`,
  REWRITE_TAC[cval_from_to_def; cval_from_int_def] THEN
  X_GEN_TAC `i:int` THEN COND_CASES_TAC THEN
  REWRITE_TAC[cval_to_int_def; cval_c2n_def] THENL
   [SUBGOAL_THEN `&(num_of_int(--i)):int = --i` SUBST1_TAC THENL
     [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_INT_ARITH_TAC; INT_ARITH_TAC];
    MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* option, pairs, sums, lists.                                               *)
(* ------------------------------------------------------------------------- *)

let cval_from_option_def = define
  `(cval_from_option (f:A->cval) NONE = Cexp_num 0) /\
   (cval_from_option f (SOME x) = Cexp_pair (Cexp_num 1) (f x))`;;

let cval_to_option_def = define
  `(cval_to_option (t:cval->A) (Cexp_num n) = NONE) /\
   (cval_to_option t (Cexp_pair x y) = SOME (t y))`;;

let CVAL_FROM_TO_OPTION = prove
 (`!f:A->cval t. cval_from_to f t
                 ==> cval_from_to (cval_from_option f) (cval_to_option t)`,
  REWRITE_TAC[cval_from_to_def] THEN REPEAT STRIP_TAC THEN
  STRUCT_CASES_TAC(ISPEC `x:A option` (cases "option")) THEN
  ASM_REWRITE_TAC[cval_from_option_def; cval_to_option_def]);;

let cval_from_pair_def = new_definition
  `cval_from_pair (f1:A->cval) (f2:B->cval) p =
     Cexp_pair (f1 (FST p)) (f2 (SND p))`;;

let CVAL_FROM_PAIR = prove
 (`!f1:A->cval f2:B->cval x y.
     cval_from_pair f1 f2 (x,y) = Cexp_pair (f1 x) (f2 y)`,
  REWRITE_TAC[cval_from_pair_def]);;

let cval_to_pair_def = define
  `(cval_to_pair (t1:cval->A) (t2:cval->B) (Cexp_pair x y) = (t1 x, t2 y)) /\
   (cval_to_pair (t1:cval->A) (t2:cval->B) (Cexp_num n) = ARB)`;;

let CVAL_FROM_TO_PAIR = prove
 (`!f1:A->cval t1 f2:B->cval t2.
     cval_from_to f1 t1 /\ cval_from_to f2 t2
     ==> cval_from_to (cval_from_pair f1 f2) (cval_to_pair t1 t2)`,
  REWRITE_TAC[cval_from_to_def; FORALL_PAIR_THM; CVAL_FROM_PAIR;
              cval_to_pair_def] THEN
  SIMP_TAC[]);;

let cval_from_sum_def = define
  `(cval_from_sum (f1:A->cval) (f2:B->cval) (INL x) =
      Cexp_pair (Cexp_num 0) (f1 x)) /\
   (cval_from_sum f1 f2 (INR y) = Cexp_pair (Cexp_num 1) (f2 y))`;;

let cval_to_sum_def = define
  `(cval_to_sum (t1:cval->A) (t2:cval->B) (Cexp_num n) = ARB) /\
   (cval_to_sum (t1:cval->A) (t2:cval->B) (Cexp_pair x y) =
     if x = Cexp_num 0 then INL (t1 y) else INR (t2 y))`;;

let CVAL_FROM_TO_SUM = prove
 (`!f1:A->cval t1 f2:B->cval t2.
     cval_from_to f1 t1 /\ cval_from_to f2 t2
     ==> cval_from_to (cval_from_sum f1 f2) (cval_to_sum t1 t2)`,
  REWRITE_TAC[cval_from_to_def] THEN REPEAT STRIP_TAC THEN
  STRUCT_CASES_TAC(ISPEC `x:A+B` (cases "sum")) THEN
  ASM_REWRITE_TAC[cval_from_sum_def; cval_to_sum_def; CVAL_INJ; ARITH_EQ]);;

let cval_from_list_def = define
  `(cval_from_list (f:A->cval) [] = Cexp_num 0) /\
   (cval_from_list f (CONS h t) = Cexp_pair (f h) (cval_from_list f t))`;;

let cval_to_list_def = define
  `(cval_to_list (t:cval->A) (Cexp_num n) = []) /\
   (cval_to_list t (Cexp_pair x y) = CONS (t x) (cval_to_list t y))`;;

let CVAL_FROM_TO_LIST = prove
 (`!f:A->cval t. cval_from_to f t
                 ==> cval_from_to (cval_from_list f) (cval_to_list t)`,
  REWRITE_TAC[cval_from_to_def] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[cval_from_list_def; cval_to_list_def]);;

(* HOL4's REV and REVERSE_REV, by which its EVAL reverses a list in linear   *)
(* time (listSimps) and cv_std translates REVERSE (candle/cval/cval_std.ml). *)
(* HOL Light has no accumulator reverse.                                     *)
let cval_rev_def = define
  `(cval_rev [] acc = acc) /\
   (cval_rev (CONS (h:A) t) acc = cval_rev t (CONS h acc))`;;

let CVAL_REVERSE_REV = prove
 (`!l:A list. REVERSE l = cval_rev l []`,
  SUBGOAL_THEN `!(l:A list) acc. cval_rev l acc = APPEND (REVERSE l) acc`
   (fun th -> REWRITE_TAC[th; APPEND_NIL]) THEN
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[cval_rev_def; REVERSE; APPEND; GSYM APPEND_ASSOC]);;

let cval_to_list_tr_def = define
  `(cval_to_list_tr (f:cval->A) (Cexp_num n) acc = REVERSE acc) /\
   (cval_to_list_tr f (Cexp_pair x y) acc =
      cval_to_list_tr f y (CONS (f x) acc))`;;

let CVAL_TO_LIST_TR_EQ = prove
 (`!f:cval->A v. cval_to_list f v = cval_to_list_tr f v []`,
  SUBGOAL_THEN
   `!f:cval->A v acc. cval_to_list_tr f v acc =
                      APPEND (REVERSE acc) (cval_to_list f v)`
   (fun th -> REWRITE_TAC[th; REVERSE; APPEND]) THEN
  GEN_TAC THEN MATCH_MP_TAC cval_INDUCT THEN
  REWRITE_TAC[cval_to_list_tr_def; cval_to_list_def; APPEND_NIL] THEN
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[REVERSE; GSYM APPEND_ASSOC; APPEND]);;

(* ------------------------------------------------------------------------- *)
(* Shapes, used by the to-functions of datatypes: the i-th element of the    *)
(* list constrains the i-th left component along the right spine (SOME n:   *)
(* it is Cexp_num n; NONE: any value), each step requiring a pair.          *)
(* ------------------------------------------------------------------------- *)

let cval_has_shape_def = define
  `(cval_has_shape (CONS (SOME n) xs) (Cexp_pair x y) <=>
      x = Cexp_num n /\ cval_has_shape xs y) /\
   (cval_has_shape (CONS NONE xs) (Cexp_pair x y) <=> cval_has_shape xs y) /\
   (cval_has_shape (CONS a xs) (Cexp_num m) <=> F) /\
   (cval_has_shape [] c <=> T)`;;

let CVAL_HAS_SHAPE_EXPAND = prove
 (`(!cv. cval_has_shape [] cv <=> T) /\
   (!xs cv. cval_has_shape (CONS NONE xs) cv <=>
            ?x y. cv = Cexp_pair x y /\ cval_has_shape xs y) /\
   (!n xs cv. cval_has_shape (CONS (SOME n) xs) cv <=>
              ?y. cv = Cexp_pair (Cexp_num n) y /\ cval_has_shape xs y)`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `cv:cval` CVAL_CASES) THEN
  REWRITE_TAC[cval_has_shape_def; CVAL_INJ; CVAL_DISTINCT] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Option destructors (HOL4's THE and IS_SOME). HOL Light's core has         *)
(* neither; Library/llist.ml defines THE, which the cval library does not    *)
(* load.                                                                     *)
(* ------------------------------------------------------------------------- *)

let cval_the_def = define
  `cval_the (SOME (x:A)) = x`;;

let cval_is_some_def = define
  `(cval_is_some (SOME (x:A)) <=> T) /\ (cval_is_some (NONE:A option) <=> F)`;;

(* ------------------------------------------------------------------------- *)
(* Sum tests (HOL4's ISL and ISR), which HOL Light lacks.                    *)
(* ------------------------------------------------------------------------- *)

let cval_isl_def = define
  `(cval_isl (INL (x:A):A+B) <=> T) /\ (cval_isl (INR (y:B):A+B) <=> F)`;;

let cval_isr_def = define
  `(cval_isr (INL (x:A):A+B) <=> F) /\ (cval_isr (INR (y:B):A+B) <=> T)`;;

let CVAL_ISL_EXISTS = prove
 (`!x:A+B. cval_isl x <=> ?a. x = INL a`,
  MATCH_MP_TAC sum_INDUCT THEN
  REWRITE_TAC[cval_isl_def; injectivity "sum"; distinctness "sum"] THEN
  MESON_TAC[]);;

let CVAL_ISR_EXISTS = prove
 (`!x:A+B. cval_isr x <=> ?b. x = INR b`,
  MATCH_MP_TAC sum_INDUCT THEN
  REWRITE_TAC[cval_isr_def; injectivity "sum"; distinctness "sum"] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas for the automation (HOL4's get_to_*, get_from_*, *_IMP).           *)
(* ------------------------------------------------------------------------- *)

let CVAL_GET_TO_PAIR = prove
 (`!t1:cval->A t2:cval->B v.
     (if cval_has_shape [NONE] v then (t1 (Cexp_fst v), t2 (Cexp_snd v))
      else ARB) = cval_to_pair t1 t2 v`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(SPEC `v:cval` CVAL_CASES) THEN
  REWRITE_TAC[cval_has_shape_def; cexp_fst_def; cexp_snd_def;
              cval_to_pair_def]);;

let CVAL_GET_TO_OPTION = prove
 (`!t:cval->A v.
     (if cval_has_shape [NONE] v then SOME (t (Cexp_snd v)) else NONE) =
     cval_to_option t v`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(SPEC `v:cval` CVAL_CASES) THEN
  REWRITE_TAC[cval_has_shape_def; cexp_snd_def; cval_to_option_def]);;

let CVAL_GET_TO_SUM = prove
 (`!t1:cval->A t2:cval->B v.
     (if cval_has_shape [SOME 0] v then INL (t1 (Cexp_snd v))
      else if cval_has_shape [NONE] v then INR (t2 (Cexp_snd v))
      else ARB) = cval_to_sum t1 t2 v`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(SPEC `v:cval` CVAL_CASES) THEN
  REWRITE_TAC[cval_has_shape_def; cexp_snd_def; cval_to_sum_def] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let CVAL_GET_TO_LIST = prove
 (`!t:cval->A v.
     (if cval_has_shape [NONE] v
      then CONS (t (Cexp_fst v)) (cval_to_list t (Cexp_snd v)) else []) =
     cval_to_list t v`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(SPEC `v:cval` CVAL_CASES) THEN
  REWRITE_TAC[cval_has_shape_def; cexp_fst_def; cexp_snd_def;
              cval_to_list_def]);;

let CVAL_GET_FROM_SUM = prove
 (`!f0:A->cval f1:B->cval v.
     (match v with INL x -> Cexp_pair (Cexp_num 0) (f0 x)
                 | INR y -> Cexp_pair (Cexp_num 1) (f1 y)) =
     cval_from_sum f0 f1 v`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `v:A+B` (cases "sum")) THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[cval_from_sum_def]);;

let CVAL_GET_FROM_OPTION = prove
 (`!f:A->cval v.
     (match v with NONE -> Cexp_num 0
                 | SOME x -> Cexp_pair (Cexp_num 1) (f x)) =
     cval_from_option f v`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `v:A option` (cases "option")) THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[cval_from_option_def]);;

let CVAL_GET_FROM_PAIR = prove
 (`!f0:A->cval f1:B->cval v.
     (match v with (v0,v1) -> Cexp_pair (f0 v0) (f1 v1)) =
     cval_from_pair f0 f1 v`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `v:A#B` PAIR_SURJECTIVE) THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[CVAL_FROM_PAIR]);;

let CVAL_FROM_PAIR_EQ_IMP = prove
 (`!f1:A->cval f2:B->cval x y1 y2.
     cval_from_pair f1 f2 x = Cexp_pair y1 y2
     ==> f1 (FST x) = y1 /\ f2 (SND x) = y2`,
  REWRITE_TAC[cval_from_pair_def; CVAL_INJ]);;

let CVAL_IMP_FROM_PAIR_EQ = prove
 (`!f1:A->cval f2:B->cval x y1 y2.
     f1 (FST x) = y1 /\ f2 (SND x) = y2
     ==> cval_from_pair f1 f2 x = Cexp_pair y1 y2`,
  SIMP_TAC[cval_from_pair_def]);;

let CVAL_FROM_OPTION_EQ_IMP = prove
 (`!f1:A->cval x y1.
     cval_from_option f1 x = Cexp_pair (Cexp_num 1) y1
     ==> f1 (cval_the x) = y1 /\ cval_is_some x`,
  GEN_TAC THEN MATCH_MP_TAC option_INDUCT THEN
  REWRITE_TAC[cval_from_option_def; cval_the_def; cval_is_some_def;
              CVAL_INJ; CVAL_DISTINCT]);;

let CVAL_IMP_FROM_OPTION_EQ = prove
 (`!f1:A->cval x y1.
     f1 (cval_the x) = y1 /\ cval_is_some x
     ==> cval_from_option f1 x = Cexp_pair (Cexp_num 1) y1`,
  GEN_TAC THEN MATCH_MP_TAC option_INDUCT THEN
  SIMP_TAC[cval_from_option_def; cval_the_def; cval_is_some_def]);;

let CVAL_TO_PAIR_IMP = prove
 (`!t1:cval->A t2:cval->B x x1 x2.
     x = cval_to_pair t1 t2 (Cexp_pair x1 x2)
     ==> FST x = t1 x1 /\ SND x = t2 x2`,
  SIMP_TAC[cval_to_pair_def]);;

let CVAL_IMP_TO_PAIR = prove
 (`!x:A#B y1 y2. FST x = y1 /\ SND x = y2 ==> x = (y1,y2)`,
  REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ]);;

let CVAL_TO_OPTION_IMP = prove
 (`!t1:cval->A x x1 x2.
     x = cval_to_option t1 (Cexp_pair x1 x2)
     ==> cval_the x = t1 x2 /\ cval_is_some x`,
  SIMP_TAC[cval_to_option_def; cval_the_def; cval_is_some_def]);;

let CVAL_IMP_TO_OPTION = prove
 (`!x:A option y1. cval_the x = y1 /\ cval_is_some x ==> x = SOME y1`,
  MATCH_MP_TAC option_INDUCT THEN
  SIMP_TAC[cval_the_def; cval_is_some_def]);;

(* ------------------------------------------------------------------------- *)
(* Verbosity of the translator's messages (HOL4's cv_memLib.sml).            *)
(* ------------------------------------------------------------------------- *)

(* A message of verbosity v is printed when v is at most the level. Errors  *)
(* and the precondition template are Cval_silent, progress Cval_quiet, the  *)
(* steps of a translation or evaluation Cval_verbose.                       *)
type cval_verbosity = Cval_silent | Cval_quiet | Cval_verbose;;

let cval_verbosity_leq v w =
  match v, w with
    Cval_silent, _ -> true
  | Cval_quiet, Cval_quiet -> true
  | Cval_quiet, Cval_verbose -> true
  | Cval_verbose, Cval_verbose -> true
  | _ -> false;;

let cval_verbosity_level = ref Cval_quiet;;

let cval_print_aux v f x =
  if cval_verbosity_leq v (!cval_verbosity_level)
  then (print_string (f x); Format.print_flush ());;
let cval_print v s = cval_print_aux v I s;;
let cval_print_term v tm = cval_print_aux v string_of_term tm;;
let cval_print_thm v th = cval_print_aux v string_of_thm th;;

(* prefix, then the printed value indented by two spaces, then suffix. *)
let cval_indent_print_aux f v prefix suffix x =
  if cval_verbosity_leq v (!cval_verbosity_level) then
    let s = implode(map (fun c -> if c = "\n" then "\n  " else c)
                        (explode (f x))) in
    cval_print v (prefix ^ "  " ^ s ^ suffix);;
let cval_indent_print_term = cval_indent_print_aux string_of_term;;
let cval_indent_print_thm = cval_indent_print_aux string_of_thm;;

(* ------------------------------------------------------------------------- *)
(* The database of from/to theorems and its lookup.                          *)
(*                                                                           *)
(* An entry is a theorem |- cval_from_to f t, or, for a type operator,       *)
(* |- cval_from_to f1 t1 /\ ... ==> cval_from_to (F f1 ..) (T t1 ..).        *)
(* cval_from_to_for ty proves cval_from_to for ty from the first entry whose *)
(* type matches, its antecedents for the argument types recursively. A type  *)
(* variable A gets the assumption cval_from_to f_A t_A.                      *)
(* ------------------------------------------------------------------------- *)

let cval_from_to_db = ref ([] : (string * thm) list);;

let cval_from_to_entry_type th =
  let c = concl th in
  let c = if is_imp c then snd(dest_imp c) else c in
  snd(dest_fun_ty(type_of(rand c)));;

(* An entry for a type that another entry already translates differently is *)
(* an error: remove the old one first with cval_from_to_delete.              *)
let cval_from_to_add name th =
  let ty = cval_from_to_entry_type th in
  let differs (n', th') =
    n' <> name &&
    (let ty' = cval_from_to_entry_type th' in
     can (type_match ty' ty) [] && can (type_match ty ty') [] &&
     not (aconv (concl th) (concl (INST_TYPE (type_match ty' ty []) th')))) in
  (match filter differs !cval_from_to_db with
     (n',_)::_ ->
       failwith ("cval_from_to_add: " ^ name ^ " translates " ^ string_of_type ty ^
                 ", which " ^ n' ^ " already translates differently; remove it " ^
                 "first with cval_from_to_delete \"" ^ n' ^ "\"")
   | [] -> ());
  cval_print Cval_verbose "\ncv_from_to:\n\n";
  cval_print_thm Cval_verbose th;
  cval_print Cval_verbose "\n\n";
  cval_from_to_db := (name,th) :: filter ((<>) name o fst) !cval_from_to_db;;

let cval_from_to_delete name =
  if not (exists ((=) name o fst) !cval_from_to_db)
  then failwith ("cval_from_to_delete: no encoding stored under " ^ name)
  else cval_from_to_db := filter ((<>) name o fst) !cval_from_to_db;;

do_list (uncurry cval_from_to_add)
  ["unit", CVAL_FROM_TO_UNIT; "bool", CVAL_FROM_TO_BOOL;
   "num", CVAL_FROM_TO_NUM; "char", CVAL_FROM_TO_CHAR;
   "int", CVAL_FROM_TO_INT;
   "option", SPEC_ALL CVAL_FROM_TO_OPTION;
   "prod", SPEC_ALL CVAL_FROM_TO_PAIR; "sum", SPEC_ALL CVAL_FROM_TO_SUM;
   "list", SPEC_ALL CVAL_FROM_TO_LIST];;

exception Cval_missing_from_to of hol_type;;

let pp_exn e =
  match e with
  | Cval_missing_from_to ty ->
      Pretty_printer.app_block "Cval_missing_from_to"
        [Pretty_printer.pp_string (string_of_type ty)]
  | _ -> pp_exn e;;

let cval_from_to_for_tyvar ty =
  let n = dest_vartype ty in
  let f = mk_var("f_" ^ n, mk_fun_ty ty `:cval`)
  and t = mk_var("t_" ^ n, mk_fun_ty `:cval` ty) in
  ASSUME(list_mk_icomb "cval_from_to" [f; t]);;

(* HOL4's from_to_for: the theorem from the database, or                    *)
(* Cval_missing_from_to for a type with no entry.                            *)
let rec cval_from_to_lookup ty =
  if is_vartype ty then cval_from_to_for_tyvar ty else
  let try_entry (_,th) =
    let i = type_match (cval_from_to_entry_type th) ty [] in
    let th1 = INST_TYPE i th in
    if not (is_imp(concl th1)) then th1 else
    let ants = conjuncts(fst(dest_imp(concl th1))) in
    let ths = map (fun a -> cval_from_to_lookup
                              (snd(dest_fun_ty(type_of(rand a))))) ants in
    MATCH_MP th1 (end_itlist CONJ ths) in
  try tryfind try_entry !cval_from_to_db
  with Failure _ ->
    if can dest_fun_ty ty
    then (cval_print Cval_silent ("cv translator encountered a function type: " ^
                                  string_of_type ty ^ "\n");
          failwith ("cval translator: function type " ^ string_of_type ty))
    else raise (Cval_missing_from_to ty);;

(* Defines the encoding of a datatype; candle/cval/cval_datatype.ml sets it. *)
let cval_define_from_to_hook = ref (fun (ty:hol_type) -> (failwith "" : unit));;

(* HOL4's from_to_thm_for: as cval_from_to_lookup, defining the encodings of *)
(* the datatypes it misses.                                                  *)
let cval_from_to_for ty =
  let rec go asked =
    try cval_from_to_lookup ty with Cval_missing_from_to nty ->
      if mem nty asked then
        failwith ("cval_from_to_for: defining " ^ string_of_type nty ^
                  " did not give it an encoding")
      else (!cval_define_from_to_hook nty; go (nty :: asked)) in
  go [];;

let cval_from_for ty = rand(rator(concl(cval_from_to_for ty)));;
let cval_to_for ty = rand(concl(cval_from_to_for ty));;

(* ------------------------------------------------------------------------- *)
(* Decoding (HOL4's EVAL with the [compute] equations of the to-functions):  *)
(* Compute.CBV_CONV, as EVAL's CBV_CONV, over a compset of the              *)
(* to-equations. The compset is set up as NUM_COMPUTE_CONV's (calc_num.ml): *)
(* numeral arithmetic, and conditionals evaluated guard first.              *)
(* cval_to_add registers equations, as [compute] does in HOL4.              *)
(* ------------------------------------------------------------------------- *)

let CVAL_EQ_CLAUSES = prove
 (`(!m n. Cexp_num m = Cexp_num n <=> m = n) /\
   (!a b c d. Cexp_pair a b = Cexp_pair c d <=> a = c /\ b = d) /\
   (!m a b. Cexp_num m = Cexp_pair a b <=> F) /\
   (!m a b. Cexp_pair a b = Cexp_num m <=> F)`,
  REWRITE_TAC[CVAL_INJ] THEN MESON_TAC[CVAL_DISTINCT]);;

(* The conversions of num_compute_add_convs (calc_num.ml), added through the *)
(* Compute module in scope: num_compute_add_convs's type is fixed to HOL     *)
(* Light's own Compute, which a development may shadow.                      *)
let cval_compset =
  let cs = Compute.bool_compset () in
  Compute.set_skip cs `COND: bool -> A -> A -> A` (Some 1);
  do_list (fun (pat, cnv) ->
             let c, args = strip_comb pat in
             Compute.add_conv (c, length args, cnv) cs)
          num_red_conv_list;
  cs;;

let cval_to_add ths = Compute.add_thms ths cval_compset;;

let cval_to_eval_conv tm = Compute.CBV_CONV cval_compset tm;;

cval_to_add
  [cval_to_unit_def; CVAL_C2B; cval_c2n_def; cval_to_char_def; LET_END_DEF;
   cval_to_int_def; cval_to_option_def; cval_to_pair_def; cval_to_sum_def;
   CVAL_TO_LIST_TR_EQ; cval_to_list_tr_def; CVAL_REVERSE_REV; cval_rev_def;
   cval_has_shape_def; cexp_fst_def; cexp_snd_def; CVAL_EQ_CLAUSES];;
