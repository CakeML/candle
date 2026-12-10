(* ------------------------------------------------------------------------- *)
(* Make it harder to accidentally use CakeML-specific code and add a         *)
(* compatibility layer.                                                      *)
(* ------------------------------------------------------------------------- *)

loads "candle/build/insulate.ml";;  (* Moves CakeML specifics.               *)
loads "candle/ocaml.ml";;           (* OCaml modules.                        *)
loads "candle/nums.ml";;            (* Load "num".                           *)
loads "candle/pretty.ml";;          (* Pretty printer code.                  *)
