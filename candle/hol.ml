(* ========================================================================= *)
(* Candle's version of hol.ml, which candle/boot/repl_glue.cml loads in its  *)
(* place. Each departure from hol.ml is marked with a CANDLE comment.        *)
(* ========================================================================= *)

(* CANDLE: the OCaml compatibility layer, which takes the place of the OCaml *)
(* standard library.                                                         *)
loads "candle/compat.ml";;

let hol_version = "3.2.0+";;

(* ------------------------------------------------------------------------- *)
(* Should eventually change to "ref(Filename.temp_dir_name)".                *)
(* However that's not available in 3.08, which is still the default          *)
(* in Cygwin, and I don't want to force people to upgrade Ocaml.             *)
(* ------------------------------------------------------------------------- *)

let temp_path = ref "/tmp";;

(* ------------------------------------------------------------------------- *)
(* Load the load/need functions.                                             *)
(* ------------------------------------------------------------------------- *)

(* CANDLE: the module Hol_loader from candle/hol_loader.ml, in place of the  *)
(* compiled hol_loader.cmo. The loading functions are directives of the      *)
(* Candle REPL, so there is no file_loader to set.                           *)
loads "candle/hol_loader.ml";;
include Hol_loader;;

(* CANDLE: no parsing extensions to load; Candle's parser follows pa_j.      *)

(* CANDLE: the module Bignum, which hol.sh loads compiled.                   *)
loads "candle/bignum.ml";;

(* ------------------------------------------------------------------------- *)
(* Load the core files.                                                      *)
(* ------------------------------------------------------------------------- *)

(* CANDLE: always hol_lib.ml. A load is a top-level directive, so            *)
(* HOLLIGHT_USE_MODULE cannot select hol_lib_use_module.ml.                  *)
loads "hol_lib.ml";;

(* CANDLE: the verified-computation primitives (cval) of Candle's kernel.    *)
loads "candle/compute.ml";;

(* ------------------------------------------------------------------------- *)
(* Install printers.                                                         *)
(* ------------------------------------------------------------------------- *)

(* CANDLE: Candle prints a value of type t with the function pp_t in scope,  *)
(* so installing a printer is defining pp_t. These are hol.ml's printers,    *)
(* as installed by set_color_printer true; nums print with candle/nums.ml's  *)
(* pp_num.                                                                   *)
let pp_func pk pv f = Pretty_printer.token (print_to_string pp_print_fpf f);;

let pp_term = Pretty_printer.token o print_to_string pp_print_colored_qterm;;
let pp_hol_type = Pretty_printer.token o print_to_string pp_print_colored_qtype;;
let pp_thm = Pretty_printer.token o print_to_string pp_print_colored_thm;;
let pp_goal = Pretty_printer.token o print_to_string pp_print_colored_goal;;
let pp_goalstack =
  Pretty_printer.token o print_to_string pp_print_colored_goalstack;;

(* ------------------------------------------------------------------------- *)
(* The help system.                                                          *)
(* ------------------------------------------------------------------------- *)

loads "help.ml";;       (* Online help using the entries in Help directory   *)
loads "database.ml";;   (* List of name-theorem pairs for search system      *)
