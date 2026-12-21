(* ========================================================================= *)
(* 4CT/cval/make_cv.ml                                                       *)
(*                                                                           *)
(* The Four Colour Theorem as ../make.ml proves it, in all its forms, with   *)
(* its computations by cv evaluation (candle/cval/cval.ml, evaluated by      *)
(* Kernel.compute) in place of call-by-value and eval_compile; Candle only.  *)
(*                                                                           *)
(*   loadt "4CT/cval/make_cv.ml";;                                           *)
(*                                                                           *)
(* README.md lists the files and how each differs from ../.                  *)
(* ========================================================================= *)

needs "Library/iter.ml";;
needs "Library/permutations.ml";;

(* ------------------------------------------------------------------------- *)
(* Multivariate and Autoformalization/planar_graph.ml (for sections P, M).   *)
(* ------------------------------------------------------------------------- *)

needs "Autoformalization/planar_graph.ml";;

prioritize_num();;

parse_as_infix("::",(23,"right"));;
override_interface("::",`CONS`);;

(* ------------------------------------------------------------------------- *)
(* Part 1: sections A-F and G's theory files through the needs of            *)
(* four_color.ml, G's computations by cv evaluation; then P and M.           *)
(* ------------------------------------------------------------------------- *)

needs "4CT/cval/four_color.ml";;

let _ = Gc.compact();;

needs "4CT/cval/four_color_planar.ml";;
needs "4CT/cval/four_color_map.ml";;

let _ = Gc.compact();;
Printf.printf
  "=== 4CT/cval/make_cv.ml: Part 1 (the mathematics) loaded ===\n%!";;

(* ------------------------------------------------------------------------- *)
(* Part 2: the 633 configurations by cv evaluation, and the theorem.         *)
(* ------------------------------------------------------------------------- *)

needs "4CT/cval/part2_final.ml";;

(* ------------------------------------------------------------------------- *)
(* The theorem in all its forms.                                             *)
(* ------------------------------------------------------------------------- *)

let REDUCIBILITY, FOUR_COLOR = p2_final();;

let FOUR_COLOR_PLANAR_GRAPH =
  MP FOUR_COLOR_PLANAR_GRAPH_OF_REDUCIBILITY REDUCIBILITY;;
let FOUR_COLOR_KURATOWSKI =
  MP FOUR_COLOR_KURATOWSKI_OF_REDUCIBILITY REDUCIBILITY;;
let FOUR_COLOR_WAGNER = MP FOUR_COLOR_WAGNER_OF_REDUCIBILITY REDUCIBILITY;;
let FOUR_COLOR_MAP = MP FOUR_COLOR_MAP_OF_REDUCIBILITY REDUCIBILITY;;
let FOUR_COLOR_MAP_EXPLICIT =
  MP FOUR_COLOR_MAP_EXPLICIT_OF_REDUCIBILITY REDUCIBILITY;;

do_list
 (fun (name,th) ->
    Printf.printf "=== 4CT/cval/make_cv.ml: %s = %s (hyps %d) ===\n%!"
      name (string_of_thm th) (length(hyp th)))
 ["FOUR_COLOR",FOUR_COLOR; "FOUR_COLOR_PLANAR_GRAPH",FOUR_COLOR_PLANAR_GRAPH;
  "FOUR_COLOR_KURATOWSKI",FOUR_COLOR_KURATOWSKI;
  "FOUR_COLOR_WAGNER",FOUR_COLOR_WAGNER; "FOUR_COLOR_MAP",FOUR_COLOR_MAP;
  "FOUR_COLOR_MAP_EXPLICIT",FOUR_COLOR_MAP_EXPLICIT];;
