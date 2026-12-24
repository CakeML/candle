(* Tests of candle/cval/cval_word.ml: functions over 8, 16, 32 and 64-bit words
   are translated, and their evaluation agrees with WORD_REDUCE_CONV on edge
   values (0, 1, the sign bit, all ones; shifts by 0, 1, width - 1, width
   and beyond). *)

needs "candle/cval/cval_tests/harness.ml";;
needs "candle/cval/cval_word.ml";;

(* The definitions over W-bit words, W a numeral type such as "8". *)
let cval_tw_templates w =
  let args = "(x:" ^ w ^ " word) (y:" ^ w ^ " word) (n:num)" in
  ["cval_tw_ops" ^ w ^ " " ^ args ^ " =
      [word_add x y; word_sub x y; word_neg x; word_mul x y;
       word_udiv x y; word_umod x y; word_and x y; word_or x y;
       word_xor x y; word_not x; word_shl x n; word_ushr x n;
       word_ishr x n; word_ror x n; word_rol x n; word n;
       word_UINT_MAX]";
   "cval_tw_cmp" ^ w ^ " " ^ args ^ " =
      [word_ult x y; word_ugt x y; word_uge x y; word_ule x y;
       word_ilt x y; word_igt x y; word_ile x y; word_ige x y;
       bit n x; bit (dimindex(:" ^ w ^ ") - 1) x]";
   "cval_tw_val" ^ w ^ " " ^ args ^ " = (val x, ival x, val y + n)";
   "cval_tw_cast" ^ w ^ " " ^ args ^ " =
      (word_zx x:8 word, word_zx x:64 word, word_sx x:16 word,
       word_sx x:64 word, word_subword x (n,4):8 word,
       word_subword y (1,n):32 word, word_join x y:128 word,
       word_join x y:12 word)"];;

let cval_tw_widths = ["8"; "16"; "32"; "64"];;

let cval_tw_defs =
  map (fun w -> w, map (fun s -> define (parse_term s)) (cval_tw_templates w))
      cval_tw_widths;;

let cval_tw_const def = fst(strip_comb(lhs(snd(strip_forall(concl def)))));;

do_list (fun (_, defs) ->
           do_list (fun d ->
                      cval_test ("trans " ^ fst(dest_const(cval_tw_const d)))
                        (fun () -> ignore(cval_trans d)))
                   defs)
        cval_tw_defs;;

let cval_tw_expected def tm =
  rhs(concl((REWRITE_CONV[def; word_UINT_MAX; DIMINDEX_CLAUSES] THENC
             NUM_REDUCE_CONV THENC WORD_REDUCE_CONV THENC
             NUM_REDUCE_CONV THENC INT_REDUCE_CONV THENC REWRITE_CONV[]) tm));;

let cval_tw_test w def (x, y, n) =
  let ty = parse_type w in
  let word k = mk_comb(mk_const("word", [ty, `:N`]), mk_numeral k) in
  let tm = list_mk_comb(cval_tw_const def, [word x; word y; mk_numeral n]) in
  cval_test_eq ("eval " ^ string_of_term tm)
    (fun () -> cval_eval tm) (mk_eq(tm, cval_tw_expected def tm));;

(* x, y, n for W-bit words. *)
let cval_tw_cases w =
  let k = int_of_string w in
  let m = power_num (num 2) (num k) in
  let h = quo_num m (num 2) in
  [num 0, num 0, num 0;
   num 1, m -/ num 1, num 1;
   m -/ num 1, num 1, num (k - 1);
   h, h -/ num 1, num k;
   h -/ num 1, h, num (k + 5);
   m -/ num 1, m -/ num 1, num 3;
   num 5, num 0, num 2;
   h +/ num 3, num 7, num (k - 1)];;

do_list (fun (w, defs) ->
           do_list (fun d -> do_list (cval_tw_test w d) (cval_tw_cases w)) defs)
        cval_tw_defs;;

(* The shifts and rotations by 0, the width and beyond, of words with the  *)
(* sign bit clear and set. *)
let cval_tw_shift_defs =
  map (fun w -> w, define (parse_term
         ("cval_tw_sh" ^ w ^ " (x:" ^ w ^ " word) (y:" ^ w ^ " word) (n:num) =
             [word_shl x n; word_ushr x n; word_ishr x n; word_ror x n;
              word_rol x n]")))
      cval_tw_widths;;

do_list (fun (w, d) ->
           cval_test ("trans " ^ fst(dest_const(cval_tw_const d)))
             (fun () -> ignore(cval_trans d));
           let k = int_of_string w in
           let m = power_num (num 2) (num k) in
           let h = quo_num m (num 2) in
           do_list (fun x ->
                      do_list (fun n -> cval_tw_test w d (x, num 0, num n))
                              [0; k; k + 1; 3 * k])
                   [num 5; h -/ num 1; h; m -/ num 1])
        cval_tw_shift_defs;;

(* A datatype with an N word field: N's encoder is unused, so the encoding  *)
(* has no parameter for it (HOL4's UnusedTypeVars) and an instance at :32,  *)
(* which has no encoding, translates. *)
let cvw_wf_INDUCT, cvw_wf_RECURSION = define_type
  "cvw_wf = Cvw_wf (N word) num";;
let cvw_wfn = define `cvw_wfn (Cvw_wf (w:32 word) n) = n + 1`;;
cval_test "N word field: encoder without N" (fun () ->
  cval_define_from_to `:(N)cvw_wf`;
  let fd,_,_,_ = assoc "cvw_wf" !cval_datatypes in
  let f = repeat rator (lhs(snd(strip_forall(hd(conjuncts(concl fd)))))) in
  if can dest_fun_ty (fst(dest_fun_ty(type_of f))) then
    failwith ("encoder has a parameter: " ^ string_of_term f));;
cval_test "N word field: trans at :32" (fun () -> ignore(cval_trans cvw_wfn));;
cval_test_eq "N word field: eval at :32"
  (fun () -> cval_eval `cvw_wfn (Cvw_wf (word 5) 3)`)
  `cvw_wfn (Cvw_wf (word 5) 3) = 4`;;

(* HOL4's automation/selftest.sml, word_tree: the encoder has a parameter    *)
(* for B only.                                                               *)
let cvw_word_tree_INDUCT, cvw_word_tree_RECURSION = define_type
  "cvw_word_tree = Cvw_Fork cvw_word_tree cvw_word_tree | Cvw_Word1 (A word)
                 | Cvw_Other B | Cvw_Word2 (C word)";;
cval_test "word_tree: encoder with a parameter for B only" (fun () ->
  cval_define_from_to `:(A,B,C)cvw_word_tree`;
  let fd,_,_,_ = assoc "cvw_word_tree" !cval_datatypes in
  let f = repeat rator (lhs(snd(strip_forall(hd(conjuncts(concl fd)))))) in
  match fst(splitlist dest_fun_ty (type_of f)) with
    [p; _] when p = mk_fun_ty `:B` `:cval` -> ()
  | _ -> failwith ("encoder: " ^ string_of_term f));;

(* One helper over N word, needed at two widths (HOL4's find_inst_def_for): *)
(* its definition is translated at each, under two names.                  *)
let cvw_inc = define `cvw_inc (w:N word) = word_add w (word 1)`;;
let cvw_inc8 = define `cvw_inc8 (w:8 word) = cvw_inc w`;;
let cvw_inc32 = define `cvw_inc32 (w:32 word) = cvw_inc w`;;
cval_test "helper at :8" (fun () -> ignore(cval_auto_trans cvw_inc8));;
cval_test "helper at :32" (fun () -> ignore(cval_auto_trans cvw_inc32));;
cval_test_eq "eval helper at :8" (fun () -> cval_eval `cvw_inc8 (word 255)`)
  `cvw_inc8 (word 255) = word 0`;;
cval_test_eq "eval helper at :32" (fun () -> cval_eval `cvw_inc32 (word 255)`)
  `cvw_inc32 (word 255) = word 256`;;

(* A mutual pair over N word, its second member needed at two widths: each  *)
(* instance has its own merged function.                                    *)
let cvw_ma = new_specification ["cvw_ma"; "cvw_mb"]
  (prove(`?ma mb. (!(w:N word) n. ma w n =
                     if n = 0 then word_add w (word 1) else mb w (n - 1)) /\
                  (!(w:N word) n. mb w n = if n = 0 then w else ma w (n - 1))`,
         EXISTS_TAC `\(w:N word) n. if EVEN n then word_add w (word 1) else w` THEN
         EXISTS_TAC `\(w:N word) n. if EVEN n then w else word_add w (word 1)` THEN
         CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONJ_TAC THEN GEN_TAC THEN
         INDUCT_TAC THEN REWRITE_TAC[EVEN; NOT_SUC; SUC_SUB1; COND_SWAP]));;
let cvw_mb8 = define `cvw_mb8 (w:8 word) = cvw_mb w 1`;;
let cvw_mb16 = define `cvw_mb16 (w:16 word) = cvw_mb w 1`;;
cval_test "mutual at :8" (fun () -> ignore(cval_auto_trans cvw_mb8));;
cval_test "mutual at :16" (fun () -> ignore(cval_auto_trans cvw_mb16));;
cval_test_eq "eval mutual at :8" (fun () -> cval_eval `cvw_mb8 (word 255)`)
  `cvw_mb8 (word 255) = word 0`;;
cval_test_eq "eval mutual at :16" (fun () -> cval_eval `cvw_mb16 (word 255)`)
  `cvw_mb16 (word 255) = word 256`;;

(* Literals of words. *)
cval_test_literal "literal" `word 200:8 word`;;
cval_test_literal "literal, list" `[word 5; word 15]:(4 word)list`;;
cval_test_literal "literal, 64" `(word 18446744073709551615:64 word, T)`;;
cval_test_not_literal "not a literal" `:8 word` `Cexp_num 256`;;
cval_test_not_literal "not a literal, pair" `:8 word`
  `Cexp_pair (Cexp_num 0) (Cexp_num 0)`;;

cval_test_summary "word";;
