(* Tests of the :int primitives: evaluation agrees with INT_REDUCE_CONV,
   for every sign combination and for division by zero. *)

needs "candle/cval/cval_tests/harness.ml";;

let cvt_iops = define
  `cvt_iops (x:int) y =
     [x + y; x - y; x * y; x div y; x rem y; --x; abs x;
      if x < y then &1 else &0; if x <= y then &1 else &0;
      if x > y then &1 else &0; if x >= y then &1 else &0]`;;
cval_test "trans iops" (fun () -> ignore(cval_trans cvt_iops));;

let cvt_inat = define `cvt_inat (x:int) = num_of_int x + 1`;;
let cvt_inat_pre = ref TRUTH;;
cval_test "trans inat" (fun () -> cvt_inat_pre := cval_trans_pre "" cvt_inat);;
cval_test_guarded "eval inat" `cvt_inat (&41)` `cval_pre_cvt_inat (&41)`
  (REWRITE_TAC[!cvt_inat_pre] THEN INT_ARITH_TAC) `cvt_inat (&41) = 42`;;
cval_test_unproved "eval inat negative" `cvt_inat (-- &1)`
  `cval_pre_cvt_inat (-- &1)` (REWRITE_TAC[!cvt_inat_pre] THEN INT_ARITH_TAC);;

let cval_test_iops x y =
  let tm = list_mk_comb(`cvt_iops`, [x; y]) in
  let expected = rhs(concl((REWRITE_CONV[cvt_iops; INT_DIV_0; INT_REM_0] THENC
                            INT_REDUCE_CONV THENC REWRITE_CONV[]) tm)) in
  cval_test_eq ("iops " ^ string_of_term x ^ " " ^ string_of_term y)
    (fun () -> cval_eval tm) (mk_eq(tm, expected));;

do_list (fun (x,y) -> cval_test_iops x y)
  [`&7:int`, `&2:int`; `-- &7:int`, `&2:int`; `&7:int`, `-- &2:int`;
   `-- &7:int`, `-- &2:int`; `&6:int`, `-- &3:int`; `-- &6:int`, `&3:int`;
   `-- &6:int`, `-- &3:int`; `&0:int`, `-- &5:int`; `-- &4:int`, `&0:int`;
   `&3:int`, `&3:int`];;

cval_test_summary "int";;
