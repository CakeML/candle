(* Tests of encodings of define_type types: mutual, nested, polymorphic
   (HOL4's automation/selftest.sml, "Testing only cv_type"). *)

needs "candle/cval/cval_tests/harness.ml";;

(* An encoding is checked by evaluating the identity on a value. *)
let cval_test_roundtrip name ty v =
  cval_test name (fun () ->
    cval_define_from_to ty;
    let f = mk_var("cvt_id_" ^ name, mk_fun_ty ty ty) in
    let x = mk_var("x", ty) in
    let def = new_definition(mk_eq(mk_comb(f, x), x)) in
    ignore(cval_trans def);
    let c = repeat rator (lhs(snd(strip_forall(concl def)))) in
    let th = cval_eval (mk_comb(c, v)) in
    if not (aconv (rhs(concl th)) v) then failwith (string_of_thm th));;

let cvt_a_INDUCT, cvt_a_RECURSION = define_type
  "cvt_a = Cvt_A1 (num list) ((cvt_a # cvt_b) list) | Cvt_A2 (cvt_a + cvt_b);
   cvt_b = Cvt_B1 | Cvt_B2 | Cvt_B3 (cvt_c option);
   cvt_c = Cvt_C1 | Cvt_C2 cvt_a A B";;
cval_test "mutual a/b/c" (fun () -> cval_define_from_to `:(num,bool)cvt_b`);;
cval_test_roundtrip "abc"
  `:(num,bool)cvt_a`
  `Cvt_A1 [1;2] [Cvt_A2 (INL (Cvt_A1 [] [])), Cvt_B3 (SOME (Cvt_C2 (Cvt_A2 (INR Cvt_B1)) 3 T))]
     : (num,bool)cvt_a`;;

let cvt_ntree_INDUCT, cvt_ntree_RECURSION = define_type
  "cvt_ntree = Cvt_Leaf | Cvt_Branch ((((cvt_ntree) + bool) option) list)";;
cval_test_roundtrip "tree" `:cvt_ntree`
  `Cvt_Branch [SOME (INL Cvt_Leaf); NONE; SOME (INR F)]`;;

(* The same operator at two types of one family is rejected. *)
let cvt_t2_INDUCT, cvt_t2_RECURSION = define_type
  "cvt_t2 = Cvt_T2N | Cvt_T2 ((cvt_t2 list) list)";;
cval_test "t2 rejected" (fun () ->
  if can cval_define_from_to `:cvt_t2` then failwith "accepted");;

let cvt_ztree_INDUCT, cvt_ztree_RECURSION = define_type
  "cvt_ztree = Cvt_ZTip | Cvt_ZLink (cvt_ztree option) | Cvt_ZFork ((cvt_ztree option) list)";;
cval_test_roundtrip "ztree" `:cvt_ztree`
  `Cvt_ZFork [SOME (Cvt_ZLink NONE); NONE; SOME Cvt_ZTip]`;;

let cvt_t1_INDUCT, cvt_t1_RECURSION = define_type
  "cvt_t1 = Cvt_T1 num (cvt_t1 list)";;
cval_test_roundtrip "t1" `:cvt_t1` `Cvt_T1 1 [Cvt_T1 2 []; Cvt_T1 3 [Cvt_T1 4 []]]`;;

let cvt_op_INDUCT, cvt_op_RECURSION = define_type "cvt_op = Cvt_Add | Cvt_Sub";;
let cvt_exp_INDUCT, cvt_exp_RECURSION = define_type
  "cvt_exp = Cvt_Var (char list) | Cvt_Const int | Cvt_Op cvt_op (cvt_exp list)";;
let cvt_prog_INDUCT, cvt_prog_RECURSION = define_type
  "cvt_prog = Cvt_Skip | Cvt_Seq cvt_prog cvt_prog | Cvt_Assign (char list) cvt_exp";;
cval_test_roundtrip "prog" `:cvt_prog`
  `Cvt_Seq (Cvt_Assign "x" (Cvt_Op Cvt_Sub [Cvt_Const (-- &3); Cvt_Var "y"])) Cvt_Skip`;;

(* Decoders (HOL4's to-functions): a constructor test per line, ARB outside
   the image when every constructor involves the family, the auxiliary list
   decoder as the instance of cval_to_list. *)
let cvt_to_eq name =
  let _,(_,td,_,_) = find ((=) name o fst) !cval_datatypes in td;;
cval_test "to t1 equation" (fun () ->
  let th = cvt_to_eq "cvt_t1" in
  if not (aconv (concl th)
    `!v. cval_to_cvt_t1 v =
         if cval_has_shape [NONE] v
         then Cvt_T1 (cval_c2n (Cexp_fst v)) (cval_to_list cval_to_cvt_t1 (Cexp_snd v))
         else ARB`)
  then failwith (string_of_thm th));;
cval_test "to outside the image" (fun () ->
  let th = cval_to_eval_conv `cval_to_cvt_t1 (Cexp_num 5)` in
  if rhs(concl th) <> `ARB:cvt_t1` then failwith (string_of_thm th);
  let th = cval_to_eval_conv `cval_to_cvt_ntree (Cexp_num 5)` in
  if rhs(concl th) <> `Cvt_Leaf` then failwith (string_of_thm th));;

(* Nesting through a datatype, and through a sum on its right only: the
   auxiliary decoder is not the operator's (its equation has other tests) and
   stays a constant. *)
let cvt_bt_INDUCT, cvt_bt_RECURSION = define_type
  "cvt_bt = Cvt_BLf A | Cvt_BNd cvt_bt cvt_bt";;
let cvt_un_INDUCT, cvt_un_RECURSION = define_type
  "cvt_un = Cvt_UN0 | Cvt_UN1 (cvt_un cvt_bt) num";;
cval_test_roundtrip "un" `:cvt_un`
  `Cvt_UN1 (Cvt_BNd (Cvt_BLf Cvt_UN0) (Cvt_BLf (Cvt_UN1 (Cvt_BLf Cvt_UN0) 3))) 9`;;
let cvt_rs_INDUCT, cvt_rs_RECURSION = define_type
  "cvt_rs = Cvt_RS (num + cvt_rs) | Cvt_RSz";;
cval_test_roundtrip "rs" `:cvt_rs` `Cvt_RS (INR (Cvt_RS (INL 4)))`;;

(* A mutual family with a parameter, a member with one constructor of two
   arguments (no tag), and a bool argument. *)
let cvt_mm_INDUCT, cvt_mm_RECURSION = define_type
  "cvt_mm = Cvt_MMa A (cvt_mn list) | Cvt_MMz ; cvt_mn = Cvt_MNb (cvt_mm option) bool";;
cval_test_roundtrip "mm" `:(num)cvt_mm`
  `Cvt_MMa 2 [Cvt_MNb (SOME Cvt_MMz) T; Cvt_MNb (SOME (Cvt_MMa 5 [])) F; Cvt_MNb NONE T]`;;
let cvt_bp_INDUCT, cvt_bp_RECURSION = define_type "cvt_bp = Cvt_BP num bool";;
cval_test_roundtrip "bp" `:cvt_bp` `Cvt_BP 7 T`;;

cval_test "from_to_delete fails on an unknown name" (fun () ->
  if can cval_from_to_delete "cvt_no_such_encoding"
  then failwith "unexpected success");;

(* Whether th mentions an auxiliary decoder of n's family. *)
let cvt_has_aux n th =
  let p = "cval_to_" ^ n ^ "_aux" in
  can (find_term (fun t -> is_const t &&
                           let s = fst(dest_const t) in
                           String.length s >= String.length p &&
                           String.sub s 0 (String.length p) = p)) (concl th);;
let cvt_has_tm tm th = can (find_term ((=) tm)) (concl th);;

(* The auxiliary decoders of un and rs are constants of their own. *)
cval_test "un and rs auxiliary decoders kept" (fun () ->
  let un = cvt_to_eq "cvt_un" and rs = cvt_to_eq "cvt_rs" in
  if not (cvt_has_aux "cvt_un" un) ||
     cvt_has_tm `cval_to_cvt_bt cval_to_cvt_un` un
  then failwith (string_of_thm un);
  if not (cvt_has_aux "cvt_rs" rs) then failwith (string_of_thm rs));;

(* The auxiliary decoders of ztree, one inside the other, are eliminated. *)
cval_test "ztree auxiliary decoders eliminated" (fun () ->
  let th = cvt_to_eq "cvt_ztree" in
  if cvt_has_aux "cvt_ztree" th ||
     not (cvt_has_tm `cval_to_list (cval_to_option cval_to_cvt_ztree)` th)
  then failwith (string_of_thm th));;

(* Nesting through a user operator whose auxiliary decoder is eliminated. *)
let cvt_ml_INDUCT, cvt_ml_RECURSION = define_type
  "cvt_ml = Cvt_MNil | Cvt_MCons A cvt_ml";;
let cvt_um_INDUCT, cvt_um_RECURSION = define_type
  "cvt_um = Cvt_UM (cvt_um cvt_ml)";;
cval_test_roundtrip "um" `:cvt_um`
  `Cvt_UM (Cvt_MCons (Cvt_UM Cvt_MNil)
            (Cvt_MCons (Cvt_UM (Cvt_MCons (Cvt_UM Cvt_MNil) Cvt_MNil)) Cvt_MNil))`;;
cval_test "um auxiliary decoder eliminated" (fun () ->
  let th = cvt_to_eq "cvt_um" in
  if cvt_has_aux "cvt_um" th ||
     not (cvt_has_tm `cval_to_cvt_ml cval_to_cvt_um` th)
  then failwith (string_of_thm th));;

(* A kept auxiliary type containing an eliminated one, and the converse. *)
let cvt_ke_INDUCT, cvt_ke_RECURSION = define_type
  "cvt_ke = Cvt_KE (num + cvt_ke list)";;
cval_test_roundtrip "ke" `:cvt_ke`
  `Cvt_KE (INR [Cvt_KE (INL 3); Cvt_KE (INR [])])`;;
let cvt_ek_INDUCT, cvt_ek_RECURSION = define_type
  "cvt_ek = Cvt_EK ((num + cvt_ek) list)";;
cval_test_roundtrip "ek" `:cvt_ek`
  `Cvt_EK [INL 2; INR (Cvt_EK [INR (Cvt_EK [])])]`;;

(* Nesting through a user operator that itself nests is not supported. *)
let cvt_rose_INDUCT, cvt_rose_RECURSION = define_type
  "cvt_rose = Cvt_Rose A (cvt_rose list)";;
let cvt_ur_INDUCT, cvt_ur_RECURSION = define_type
  "cvt_ur = Cvt_URz | Cvt_UR (cvt_ur cvt_rose)";;
cval_test "ur rejected" (fun () ->
  if can cval_define_from_to `:cvt_ur` then failwith "accepted");;

(* Ten constructors, mixed: the case tree and equality. *)
let cvt_ten_INDUCT, cvt_ten_RECURSION = define_type
  "cvt_ten = Cvt_Te0 | Cvt_Te1 num | Cvt_Te2 | Cvt_Te3 bool num | Cvt_Te4 |
             Cvt_Te5 (num list) | Cvt_Te6 | Cvt_Te7 num | Cvt_Te8 | Cvt_Te9 cvt_ten";;
let cvt_tenf = define
  `(cvt_tenf Cvt_Te0 = 0) /\ (cvt_tenf (Cvt_Te1 n) = n + 1) /\
   (cvt_tenf Cvt_Te2 = 2) /\ (cvt_tenf (Cvt_Te3 b n) = if b then n else 3) /\
   (cvt_tenf Cvt_Te4 = 4) /\ (cvt_tenf (Cvt_Te5 l) = LENGTH l + 5) /\
   (cvt_tenf Cvt_Te6 = 6) /\ (cvt_tenf (Cvt_Te7 n) = n + 7) /\
   (cvt_tenf Cvt_Te8 = 8) /\ (cvt_tenf (Cvt_Te9 t) = cvt_tenf t + 9)`;;
let cvt_teneq = define `cvt_teneq (x:cvt_ten) y <=> x = y`;;
cval_test "trans tenf" (fun () -> ignore(cval_trans cvt_tenf));;
cval_test "trans teneq" (fun () -> ignore(cval_trans cvt_teneq));;
do_list (fun (v, r) ->
  let tm = mk_comb(`cvt_tenf`, v) in
  cval_test_eq ("eval " ^ string_of_term tm) (fun () -> cval_eval tm)
    (mk_eq(tm, mk_small_numeral r)))
  [`Cvt_Te0`, 0; `Cvt_Te1 4`, 5; `Cvt_Te2`, 2; `Cvt_Te3 T 10`, 10;
   `Cvt_Te3 F 10`, 3; `Cvt_Te4`, 4; `Cvt_Te5 [1;2]`, 7; `Cvt_Te6`, 6;
   `Cvt_Te7 1`, 8; `Cvt_Te8`, 8; `Cvt_Te9 (Cvt_Te9 Cvt_Te2)`, 20];;
do_list (fun (x, y, r) ->
  let tm = list_mk_comb(`cvt_teneq`, [x; y]) in
  cval_test_eq ("eval " ^ string_of_term tm) (fun () -> cval_eval tm)
    (mk_eq(tm, if r then `T` else `F`)))
  [`Cvt_Te3 T 1`, `Cvt_Te3 T 1`, true; `Cvt_Te3 T 1`, `Cvt_Te3 F 1`, false;
   `Cvt_Te0`, `Cvt_Te2`, false; `Cvt_Te1 0`, `Cvt_Te0`, false;
   `Cvt_Te9 Cvt_Te4`, `Cvt_Te9 Cvt_Te4`, true;
   `Cvt_Te9 Cvt_Te4`, `Cvt_Te9 Cvt_Te6`, false;
   `Cvt_Te5 [1]`, `Cvt_Te5 [1;2]`, false; `Cvt_Te8`, `Cvt_Te8`, true];;

(* Three type parameters. *)
let cvt_tp_INDUCT, cvt_tp_RECURSION = define_type
  "cvt_tp = Cvt_TP A B C | Cvt_TQ (cvt_tp list)";;
cval_test_roundtrip "tp" `:(num,bool,num list)cvt_tp`
  `Cvt_TQ [Cvt_TP 1 T [2;3]; Cvt_TQ []] : (num,bool,num list)cvt_tp`;;

(* A constructor without a rep theorem, its type's encoding defined: asking *)
(* for the encoding adds nothing, so the translation reports the missing    *)
(* rep instead of retrying. *)
let cvt_rt_INDUCT, cvt_rt_RECURSION = define_type
  "cvt_rt = Cvt_rtA num | Cvt_rtB";;
let cvt_rtf = define `cvt_rtf (n:num) = Cvt_rtA n`;;
cval_test "missing constructor rep reported" (fun () ->
  cval_define_from_to `:cvt_rt`;
  cval_rep_delete "cval_rep_cvt_rt_constructors";
  match (try ignore(cval_trans cvt_rtf); None with Failure m -> Some m) with
    None -> failwith "translated"
  | Some m ->
      let k = "no rep theorem for" in
      let rec has i = i + String.length k <= String.length m &&
                      (String.sub m i (String.length k) = k || has (i + 1)) in
      if not (has 0) then failwith m);;

(* A datatype with a type parameter named Z: the case constant's result type *)
(* is another type variable.                                                *)
let cvt_zbox_INDUCT, cvt_zbox_RECURSION = define_type "cvt_zbox = Cvt_ZBox Z";;
let cvt_zboxz = define `cvt_zboxz (Cvt_ZBox (n:num)) <=> n = 0`;;
cval_test "Z parameter: trans" (fun () -> ignore(cval_trans cvt_zboxz));;
cval_test_eq "Z parameter: eval" (fun () -> cval_eval `cvt_zboxz (Cvt_ZBox 3)`)
  `cvt_zboxz (Cvt_ZBox 3) <=> F`;;

(* A type define_type did not make has no encoding to define. *)
cval_test "no encoding for :real" (fun () ->
  match (try ignore(cval_from_to_for `:real`); None with Failure m -> Some m) with
    None -> failwith "encoded"
  | Some m ->
      let k = "was not made by define_type" in
      let rec has i = i + String.length k <= String.length m &&
                      (String.sub m i (String.length k) = k || has (i + 1)) in
      if not (has 0) then failwith m);;

(* A constructor argument whose type has no encoding and contains a function *)
(* type (HOL4's check_for_fun_ty).                                           *)
let cvt_hoc_INDUCT, cvt_hoc_RECURSION =
  define_type "cvt_hoc = Cvt_Hoc ((num->num)list)";;
cval_test "higher-order constructor rejected" (fun () ->
  match (try ignore(cval_from_to_for `:cvt_hoc`); None with Failure m -> Some m) with
    None -> failwith "encoded"
  | Some m ->
      if m <> "cval_define_from_to: constructor Cvt_Hoc is higher-order"
      then failwith m);;

(* The progress messages at Cval_verbose, for a family that needs another   *)
(* datatype's encoding first.                                                *)
let cvt_vb_INDUCT, cvt_vb_RECURSION = define_type "cvt_vb = Cvt_Vb num";;
let cvt_vc_INDUCT, cvt_vc_RECURSION = define_type "cvt_vc = Cvt_Vc cvt_vb";;
let cvt_vcn = define `cvt_vcn (Cvt_Vc (Cvt_Vb n)) = n + 1`;;
cval_test "verbose: datatypes" (fun () ->
  cval_verbosity_level := Cval_verbose;
  let r = try cval_define_from_to `:cvt_vc`; cval_trans cvt_vcn
          with e -> (cval_verbosity_level := Cval_quiet; raise e) in
  cval_verbosity_level := Cval_quiet; ignore r);;
cval_test_eq "verbose: datatypes eval" (fun () -> cval_eval `cvt_vcn (Cvt_Vc (Cvt_Vb 4))`)
  `cvt_vcn (Cvt_Vc (Cvt_Vb 4)) = 5`;;

cval_test_summary "dtype";;
