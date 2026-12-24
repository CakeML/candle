(* ========================================================================= *)
(* The module Hol_loader, served in place of hol_loader.ml.                  *)
(*                                                                           *)
(* loads, loadt, needs and #use are directives of the Candle REPL            *)
(* (candle/boot/repl_glue.cml): each takes a string literal followed by ;;   *)
(* at the top level, and the file's contents take the directive's place.    *)
(* Of upstream's other values, only hol_dir, hol_expand_directory,           *)
(* load_path and file_on_path are defined, with upstream's meaning except    *)
(* that hol_dir is "." (the directory the REPL loads from) rather than an    *)
(* absolute path, and that the directives do not expand "$" in load_path.    *)
(* ========================================================================= *)

module Hol_loader = struct

let hol_dir = ref ".";;

(* Paths map initial "$/" to !hol_dir dynamically; use $$ to get the actual  *)
(* $ character at the start of a directory.                                  *)

let hol_expand_directory s =
  if s = "$" || s = "$/" then !hol_dir
  else if s = "$$" then "$"
  else if String.length s <= 2 then s
  else if String.sub s 0 2 = "$$" then (String.sub s 1 (String.length s - 1))
  else if String.sub s 0 2 = "$/"
  then Filename.concat (!hol_dir) (String.sub s 2 (String.length s - 2))
  else s;;

(* The directories in which the directives look for a file. *)

let load_path = Cakeml.loadPath;;

let file_on_path p s =
  if not (Filename.is_relative s) then s else
  let p' = List.map hol_expand_directory p in
  let d = List.find (fun d -> Candle.file_readable (Filename.concat d s)) p' in
  Filename.concat d s;;

end;;
