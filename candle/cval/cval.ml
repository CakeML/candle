(* ========================================================================= *)
(* The cval translator: translating HOL Light definitions into functions     *)
(* over :cval, evaluated by Candle's verified compute primitive              *)
(* (Kernel.compute, candle/compute.ml). Load with                            *)
(* needs "candle/cval/cval.ml".                                              *)
(* Words: needs "candle/cval/cval_word.ml" (loads Library/words.ml).         *)
(*                                                                           *)
(* A port of HOL4's cv translator (src/num/theories/cv_compute, BSD          *)
(* licence).                                                                 *)
(* ========================================================================= *)

needs "candle/cval/cval_base.ml";;
needs "candle/cval/cval_define.ml";;
needs "candle/cval/cval_type.ml";;
needs "candle/cval/cval_rep.ml";;
needs "candle/cval/cval_prim.ml";;
needs "candle/cval/cval_trans.ml";;
needs "candle/cval/cval_datatype.ml";;
needs "candle/cval/cval_oneline.ml";;
needs "candle/cval/cval_std.ml";;
needs "candle/cval/cval_literal.ml";;
