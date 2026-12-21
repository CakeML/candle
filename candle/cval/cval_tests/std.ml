(* Tests of the standard translations (candle/cval/cval_std.ml) and of      *)
(* cval_auto_trans.                                                          *)

needs "candle/cval/cval_tests/harness.ml";;

(* cval_eval tm against HOL Light's own evaluation conv tm. *)
let cval_test_ref name tm conv =
  cval_test name (fun () ->
    let th = cval_eval tm and r = conv tm in
    if hyp th <> [] || not (aconv (concl th) (concl r)) then
      failwith ("got " ^ string_of_thm th ^ ", HOL Light: " ^ string_of_thm r));;

let cval_test_ev ths = REWRITE_CONV ths THENC NUM_REDUCE_CONV THENC REWRITE_CONV[];;

let cval_test_len = REWRITE_TAC[LENGTH] THEN ARITH_TAC;;

cval_test_ref "FST" `FST (1, [T])` (cval_test_ev[FST]);;
cval_test_ref "SND" `SND (1, [T])` (cval_test_ev[SND]);;

(* Option and sum guards on constructors reduce, as in HOL4's std_ss. *)
cval_test_ref "cval_the" `cval_the (SOME 3)` (cval_test_ev[cval_the_def]);;
cval_test_unproved "cval_the NONE" `cval_the (NONE:num option)` `F`
  (REWRITE_TAC[]);;
cval_test_ref "cval_is_some" `cval_is_some (SOME [T])`
  (cval_test_ev[cval_is_some_def]);;
cval_test_ref "cval_is_some NONE" `cval_is_some (NONE:num option)`
  (cval_test_ev[cval_is_some_def]);;

cval_test_ref "OUTL" `OUTL (INL 3:num+bool)` (cval_test_ev[OUTL]);;
cval_test_unproved "OUTL INR" `OUTL (INR T:num+bool)` `F` (REWRITE_TAC[]);;
cval_test_ref "OUTR" `OUTR (INR [2]:bool+num list)` (cval_test_ev[OUTR]);;
cval_test_unproved "OUTR INL" `OUTR (INL 3:num+bool)` `F` (REWRITE_TAC[]);;
cval_test_ref "cval_isl" `cval_isl (INL 3:num+bool)` (cval_test_ev[cval_isl_def]);;
cval_test_ref "cval_isr" `cval_isr (INL 3:num+bool)` (cval_test_ev[cval_isr_def]);;

(* A sum computed by a translated function: the guard is evaluated. *)
let cvt_h = define `cvt_h n = if n < 5 then INL n else INR (7 < n)`;;
cval_test "trans h" (fun () -> ignore(cval_trans cvt_h));;
cval_test_by_eval "OUTL of a call" `OUTL (cvt_h 3)` `cval_isl (cvt_h 3)`
  `OUTL (cvt_h 3) = 3`;;
cval_test_unproved "OUTL of a call outside" `OUTL (cvt_h 6)` `cval_isl (cvt_h 6)`
  (REWRITE_TAC[cvt_h; cval_isl_def] THEN CONV_TAC NUM_REDUCE_CONV THEN
   REWRITE_TAC[cval_isl_def]);;

(* List guards stay, as in HOL4. *)
cval_test_guarded "HD" `HD [4;5]` `~([4;5] = [])` (REWRITE_TAC[NOT_CONS_NIL])
  `HD [4;5] = 4`;;
cval_test_unproved "HD []" `HD ([]:num list)` `F` (REWRITE_TAC[]);;
cval_test_guarded "TL" `TL [4;5]` `~([4;5] = [])` (REWRITE_TAC[NOT_CONS_NIL])
  `TL [4;5] = [5]`;;
cval_test_unproved "TL []" `TL ([]:num list)` `F` (REWRITE_TAC[]);;
cval_test_ref "NULL" `NULL [1]` (cval_test_ev[NULL]);;
cval_test_ref "NULL []" `NULL ([]:num list)` (cval_test_ev[NULL]);;
cval_test_ref "APPEND" `APPEND [1;2] [3]` (cval_test_ev[APPEND]);;
cval_test_ref "APPEND bool" `APPEND [] [T;F]` (cval_test_ev[APPEND]);;

cval_test_guarded "EL" `EL 1 [5;6;7]` `1 < LENGTH [5;6;7]` cval_test_len
  `EL 1 [5;6;7] = 6`;;
cval_test_guarded "EL 2" `EL 2 [5;6;7]` `2 < LENGTH [5;6;7]` cval_test_len
  `EL 2 [5;6;7] = 7`;;
cval_test_unproved "EL out of range" `EL 3 [5;6;7]` `3 < LENGTH [5;6;7]`
  cval_test_len;;
cval_test "EL raw and decoded guards agree" (fun () ->
  let a = cval_eval `EL 1 [5;6;7]` and b = cval_eval_raw `EL 1 [5;6;7]` in
  if not (aconv (fst(dest_imp(concl a))) (fst(dest_imp(concl b))))
  then failwith ("got " ^ string_of_thm a ^ " and " ^ string_of_thm b));;

cval_test_ref "LENGTH" `LENGTH [1;2;3]` LENGTH_CONV;;
cval_test_ref "LENGTH bool" `LENGTH [T;F]` LENGTH_CONV;;
cval_test_ref "REVERSE" `REVERSE [1;2;3]` REVERSE_CONV;;

cval_test_eq "BUTLAST" (fun () -> cval_eval `BUTLAST [1;2;3]`)
  `BUTLAST [1;2;3] = [1;2]`;;
cval_test_eq "BUTLAST []" (fun () -> cval_eval `BUTLAST ([]:num list)`)
  `BUTLAST ([]:num list) = []`;;
cval_test_guarded "LAST" `LAST [1;2;3]` `~([1;2;3] = [])`
  (REWRITE_TAC[NOT_CONS_NIL]) `LAST [1;2;3] = 3`;;
cval_test_unproved "LAST []" `LAST ([]:num list)` `F` (REWRITE_TAC[]);;

cval_test_ref "MEM" `MEM 2 [1;2]` (cval_test_ev[MEM]);;
cval_test_ref "MEM absent" `MEM 3 [1;2]` (cval_test_ev[MEM]);;
cval_test_ref "MEM list" `MEM [T] [[F];[T]]` (cval_test_ev[MEM; CONS_11]);;

cval_test_ref "REPLICATE" `REPLICATE 3 T`
  (RATOR_CONV(RAND_CONV(REDEPTH_CONV num_CONV)) THENC REWRITE_CONV[REPLICATE]);;

cval_test_guarded "ASSOC" `ASSOC 2 [(1,T);(2,F)]` `MEM 2 (MAP FST [(1,T);(2,F)])`
  (REWRITE_TAC[MAP; FST; MEM] THEN ARITH_TAC) `ASSOC 2 [(1,T);(2,F)] = F`;;
cval_test_unproved "ASSOC absent" `ASSOC 3 [(1,T);(2,F)]`
  `MEM 3 (MAP FST [(1,T);(2,F)])` (REWRITE_TAC[MAP; FST; MEM] THEN ARITH_TAC);;
cval_test_by_eval "ASSOC two steps" `ASSOC 2 [(1,T);(2,F)]`
  `MEM 2 (MAP FST [(1,T);(2,F)])` `ASSOC 2 [(1,T);(2,F)] = F`;;

cval_test_guarded "ZIP" `ZIP [1;2] [T;F]` `LENGTH [1;2] <= LENGTH [T;F]`
  cval_test_len `ZIP [1;2] [T;F] = [1,T; 2,F]`;;
cval_test_guarded "ZIP longer" `ZIP [1] [T;F]` `LENGTH [1] <= LENGTH [T;F]`
  cval_test_len `ZIP [1] [T;F] = [1,T]`;;
cval_test_unproved "ZIP shorter" `ZIP [1;2] [T]` `LENGTH [1;2] <= LENGTH [T]`
  cval_test_len;;

cval_test_ref "I" `I 5` (cval_test_ev[I_THM]);;
cval_test_ref "o" `(SUC o SUC) 3` (cval_test_ev[o_THM]);;

cval_test_ref "MAP FST" `MAP FST [(1,T);(2,F)]` (cval_test_ev[MAP; FST]);;
cval_test_ref "MAP SND" `MAP SND [(1,T);(2,F)]` (cval_test_ev[MAP; SND]);;

cval_test_eq "FACT" (fun () -> cval_eval `FACT 10`) `FACT 10 = 3628800`;;

(* The characterisations rewrite the preconditions of later translations. *)
let cvt_el1 = define `cvt_el1 n (l:num list) = EL n l + 1`;;
let cvt_el1_pre = ref TRUTH;;
cval_test "pre rewritten" (fun () ->
  let p = cval_trans_pre "" cvt_el1 in
  cvt_el1_pre := p;
  if not (aconv (rhs(snd(strip_forall(concl p)))) `n < LENGTH (l:num list)`)
  then failwith ("got " ^ string_of_thm p));;
cval_test_guarded "eval pre rewritten" `cvt_el1 1 [5;6]` `cval_pre_cvt_el1 1 [5;6]`
  (REWRITE_TAC[!cvt_el1_pre] THEN cval_test_len) `cvt_el1 1 [5;6] = 7`;;

(* A conjunction guarding a partial function: its precondition is not       *)
(* guarded until CVAL_CONJ_EQ_IF and CVAL_IF_NOT make it a conditional.      *)
let cvt_hd0 = define `cvt_hd0 (l:num list) <=> ~(l = []) /\ HD l = 0`;;
cval_test "conjunction: precondition" (fun () ->
  if can cval_trans cvt_hd0 then failwith "translated as total");;
let cvt_hd0g = define `cvt_hd0g (l:num list) <=> ~(l = []) /\ HD l = 0`;;
cval_test "conjunction as conditional: total" (fun () ->
  ignore(cval_trans (PURE_REWRITE_RULE[CVAL_CONJ_EQ_IF; CVAL_IF_NOT] cvt_hd0g)));;
cval_test_eq "eval conjunction as conditional" (fun () -> cval_eval `cvt_hd0g []`)
  `cvt_hd0g [] <=> F`;;

(* Accumulator forms (HOL4's LEN, REV, replicate_acc, GENLIST). *)
cval_test_eq "eval LENGTH" (fun () -> cval_eval `LENGTH [T;F;T]`)
  `LENGTH [T;F;T] = 3`;;
cval_test_eq "eval REVERSE" (fun () -> cval_eval `REVERSE [1;2;3]`)
  `REVERSE [1;2;3] = [3;2;1]`;;
cval_test_eq "eval REPLICATE" (fun () -> cval_eval `REPLICATE 2 F`)
  `REPLICATE 2 F = [F;F]`;;
let cvt_g = define `cvt_g n = list_of_seq (\i. i * 2) n`;;
cval_test "trans list_of_seq" (fun () -> ignore(cval_auto_trans cvt_g));;
cval_test_eq "eval list_of_seq" (fun () -> cval_eval `cvt_g 3`)
  `cvt_g 3 = [0;2;4]`;;

(* Dependencies translated first. *)
let cvt_a0 = define `cvt_a0 (l:num list) = LENGTH l + 1`;;
let cvt_a1 = define `cvt_a1 l = cvt_a0 (REVERSE l) * 2`;;
cval_test "auto_trans" (fun () -> ignore(cval_auto_trans cvt_a1));;
cval_test_eq "eval auto" (fun () -> cval_eval `cvt_a1 [7;8]`) `cvt_a1 [7;8] = 6`;;

cval_test_summary "std";;
