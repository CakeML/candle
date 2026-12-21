(* ========================================================================= *)
(* 4CT/cval/part1_cv_presentations.ml                                        *)
(*                                                                           *)
(* A variant of presentations.ml: the seven presentation lemmas, exclude5,   *)
(* ..., exclude11 (excluded_arity (:A) n for n = 5..11), with the scripts    *)
(* run through part1_cv_present.ml's interpreter, every evaluation by cv     *)
(* code.                                                                     *)
(* ========================================================================= *)

needs "4CT/cval/part1_cv_present.ml";;

let p1cv_exclude5 = p1cv_prove_exclude 5 present5_steps;;
let p1cv_exclude6 = p1cv_prove_exclude 6 present6_steps;;
let p1cv_exclude7 = p1cv_prove_exclude 7 present7_steps;;
let p1cv_exclude8 = p1cv_prove_exclude 8 present8_steps;;
let p1cv_exclude9 = p1cv_prove_exclude 9 present9_steps;;
let p1cv_exclude10 = p1cv_prove_exclude 10 present10_steps;;
let p1cv_exclude11 = p1cv_prove_exclude 11 present11_steps;;
