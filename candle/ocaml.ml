(* ------------------------------------------------------------------------- *
 * Prelude
 * ------------------------------------------------------------------------- *)

let (==) x y = Cake.Runtime.ptrEq x y;;
let (!=) x y = not (Cake.Runtime.ptrEq x y);;

let ref x = Ref x;;

let (/) x y = Cake.Int.quot x y;;
let (mod) x y = Cake.Int.rem x y;;
let (-.) x y = Cake.Double.(-) x y;;
let (+.) x y = Cake.Double.(+) x y;;
let ( *.) x y = Cake.Double.( * ) x y;;
let (/.) x y = Cake.Double.(/) x y;;
let ( ** ) x y = Cake.Double.pow x y;;
let (||) x y = x || y;;

let log x = Cake.Double.ln x;;

(* negint and negfloat come from repl_glue.cml: Candle syntax cannot
   write ~, and CakeML syntax cannot write ~- nor ~-. *)
let (~-) x = negint x;;
let (~-.) x = negfloat x;;

let failwith msg = raise (Failure msg);;

exception Sys_error of string;;
exception Invalid_argument of string;;
exception End_of_file;;
exception Not_found;;

(* This is the pretty printer for exceptions, and you need to update it
   each time you add an exception definition if you want it to print something
   informative (see e.g. exception Unchanged in lib.ml).
 *)

let pp_exn e =
  match e with
  | Chr  -> Pretty_printer.token "Chr"
  | Div  -> Pretty_printer.token "Div"
  | Bind -> Pretty_printer.token "Bind"
  | Subscript -> Pretty_printer.token "Subscript"
  | Interrupt -> Pretty_printer.token "Interrupt"
  | Failure s -> Pretty_printer.app_block "Failure" [Pretty_printer.pp_string s]
  | Sys_error s ->
     Pretty_printer.app_block "Sys_error" [Pretty_printer.pp_string s]
  | Invalid_argument s ->
     Pretty_printer.app_block "Invalid_argument" [Pretty_printer.pp_string s]
  | End_of_file -> Pretty_printer.token "End_of_file"
  | Not_found -> Pretty_printer.token "Not_found"
  | _ -> Pretty_printer.token "<exn>";;

(* Some conversions in OCaml style: *)

let string_of_int n =
  if n < 0 then "-" ^ Cake.Int.toString (-n)
  else Cake.Int.toString n
;;

let pp_int n = Pretty_printer.token (string_of_int n);;

let pp_rat r =
  let n = Cake.Rat.numerator r in
  let d = Cake.Rat.denominator r in
  Pretty_printer.token (string_of_int n ^ "/" ^ string_of_int d)
;;

let string_of_float = Cake.Double.toString;;

let int_of_string = Cake.Option.valOf o Cake.Int.fromString;;

(* Left shifting integers. HOL Light expects these to not be bigints, so I
   suppose we can just map in and out of word64. *)
let (lsl) x y =
  Cake.Word64.toInt
    (Cake.Word64.(<<) (Cake.Word64.fromInt x) (Cake.Word64.fromInt y));;
let (lsr) x y =
  Cake.Word64.toInt
    (Cake.Word64.(>>) (Cake.Word64.fromInt x) (Cake.Word64.fromInt y));;

let (land) x y =
  Cake.Word64.toInt
    (Cake.Word64.andb (Cake.Word64.fromInt x) (Cake.Word64.fromInt y));;
let (lor) x y =
  Cake.Word64.toInt
    (Cake.Word64.orb (Cake.Word64.fromInt x) (Cake.Word64.fromInt y));;
let (lxor) x y =
  Cake.Word64.toInt
    (Cake.Word64.xorb (Cake.Word64.fromInt x) (Cake.Word64.fromInt y));;
let lnot x =
  Cake.Word64.toInt (Cake.Word64.notb (Cake.Word64.fromInt x));;


(* TODO Need a better string escaping thing. *)
let escaped =
  let rec escape cs =
    match cs with
    | [] -> []
    | '\\'::l -> '\\'::'\\'::escape l
    | '\b'::l -> '\\'::'b'::escape l
    | '\t'::l -> '\\'::'t'::escape l
    | '\n'::l -> '\\'::'n'::escape l
    | '"'::l -> '\\'::'"'::escape l
    | c::l -> c::escape l in
  fun s -> Cake.String.implode (escape (Cake.String.explode s));;

(* Add printers for things we deal with differently, e.g. bool, app_list, etc *)

let pp_bool b = Pretty_printer.token (if b then "true" else "false");;

let pp_char c =
  Pretty_printer.token ("'" ^ escaped (Cake.String.str c)  ^ "'");;

let rec pp_app_list f xs =
  match xs with
  | Nil -> Pretty_printer.token "Nil"
  | List xs ->
      Pretty_printer.app_block "List" [Pretty_printer.pp_list f xs]
  | Append (l, r) ->
      Pretty_printer.app_block "Append" [
        Pretty_printer.tuple [pp_app_list f l; pp_app_list f r]]
;;

let abs x = if x < 0 then -x else x;;

let ignore x = x; ();;

let rec rev_append xs acc =
  match xs with
  | [] -> acc
  | x::xs -> rev_append xs (x::acc);;

let concat_map f =
  let rec concat acc xs =
    match acc with
    | [] -> map xs
    | a::acc -> a::concat acc xs
  and map xs =
    match xs with
    | [] -> []
    | x::xs -> concat (f x) xs in
  map;;

(* ------------------------------------------------------------------------- *
 * OCaml standard library
 * ------------------------------------------------------------------------- *)

(* TODO Maybe it would be good to preallocate a single array for all FFI calls *)

let invalid_arg s = raise (Invalid_argument s);;

let open_in name = try Text_io.openIn name
  with Text_io.Bad_file_name -> raise (Sys_error ("open_in " ^ name))
;;

let open_out name = Text_io.openOut name;;

let stdout = Text_io.stdOut;;

let output_char oc c = Text_io.output1 oc c;;

let output_string oc s = Text_io.output oc s;;

let close_in fd = Text_io.closeIn fd;;

let close_out fd = Text_io.closeOut fd;;

let input_line fd =
  match Text_io.inputLine fd with
  | Some l -> l
  | None -> raise End_of_file
;;

(* There isn't really a maximal integer since we have bignums. *)
let max_int = 2305843009213693951  (* 2^61 - 1 *)
let float_of_int x = Cake.Double.fromInt x
let int_of_float x = Cake.Double.toInt x
let floor x = Cake.Double.floor x

(* General helpers. May be moved. *)
module Candle = struct
  let ordering_to_int cmp x y =
    match cmp x y with
    | Equal -> 0
    | Less -> ~-1
    | Greater -> 1
  ;;
  let int_to_ordering cmp x y =
    let r = cmp x y in
    if r < 0 then Less
    else if r > 0 then Greater
    else Equal
  ;;
  let triple_compare cmp1 cmp2 cmp3 (a1, b1, c1) (a2, b2, c2) =
    match cmp1 a1 a2 with
    | 0 ->
      (match cmp2 b1 b2 with
       | 0 -> cmp3 c1 c2
       | c -> c)
    | c -> c
  (* Targets of candle/boot's lowering of for and while loops. *)
  let rec for_to i hi f = if i > hi then () else (f i; for_to (i + 1) hi f)
  let rec for_downto i lo f = if i < lo then () else (f i; for_downto (i - 1) lo f)
  let rec while_loop c b = if c () then (b (); while_loop c b) else ()
  (* The representation of Lazy.t; candle/boot lowers lazy e to
     lazy_from_fun (fun _ -> e). *)
  type 'a lazy_state =
      Lazy_delayed of (unit -> 'a)
    | Lazy_forcing
    | Lazy_value of 'a
    | Lazy_raised of exn
  type 'a lazy_t = Lazy_cell of 'a lazy_state ref
  let lazy_from_fun f = Lazy_cell (ref (Lazy_delayed f))
end;;

exception Assert_failure of (string * int * int);;

module Lazy = struct
  type 'a t = 'a Candle.lazy_t
  exception Undefined
  let from_fun f = Candle.lazy_from_fun f
  let from_val v = Candle.Lazy_cell (ref (Candle.Lazy_value v))
  let force (Candle.Lazy_cell r) =
    match !r with
      Candle.Lazy_value v -> v
    | Candle.Lazy_raised e -> raise e
    | Candle.Lazy_forcing -> raise Undefined
    | Candle.Lazy_delayed f ->
        r := Candle.Lazy_forcing;
        (try let v = f () in r := Candle.Lazy_value v; v
         with e -> (r := Candle.Lazy_raised e; raise e))
end;;

let pp_exn e =
  match e with
  | Assert_failure ("", 0, 0) ->
      Pretty_printer.token "Assert_failure (an assert failed; Candle does not record its location)"
  | Assert_failure (f, l, c) ->
      Pretty_printer.app_block "Assert_failure"
        [Pretty_printer.tuple [Pretty_printer.pp_string f;
           Pretty_printer.token (string_of_int l);
           Pretty_printer.token (string_of_int c)]]
  | Lazy.Undefined -> Pretty_printer.token "Lazy.Undefined"
  | _ -> pp_exn e;;

module Bytes = struct
  let length s = Cake.Word8_array.length s
  (* NOTE OCaml also raises Invalid_argument if  n > Sys.max_string_length;
       additionally, OCaml returns an uninitialized sequence with
       arbitrary bytes. *)
  let create n =
    if n < 0 then invalid_arg "Bytes.create: negative argument" else
      Cake.Word8_array.array n (Cake.Word8.fromInt 0)
  (* NOTE OCaml can raise Invalid_argument in get, set, blit_string.
       Unsure how the CakeML handle out-of-bounds accesses. *)
  let get s n = Cake.Word8_array.sub s n
  let set s n c = Cake.Word8_array.update s n c
  let blit_string src src_pos dst dst_pos len =
    Cake.Word8_array.copyVec src src_pos len dst dst_pos
  let to_string s = Cake.Word8_array.substring s 0 (length s)

  let set_uint64_le b i v =
  (* loop-unrolling + hard-coding the divisor gives us some instruction
     level parallelism. Since Word8.fromInt = n2w, by n2w_mod we don't need to
     do an explicit mod operation. *)
    set b i       (Cake.Word8.fromInt v);
    set b (i + 1) (Cake.Word8.fromInt (Cake.Int.div v 256));
    set b (i + 2) (Cake.Word8.fromInt (Cake.Int.div v 65536));
    set b (i + 3) (Cake.Word8.fromInt (Cake.Int.div v 16777216));
    set b (i + 4) (Cake.Word8.fromInt (Cake.Int.div v 4294967296));
    set b (i + 5) (Cake.Word8.fromInt (Cake.Int.div v 1099511627776));
    set b (i + 6) (Cake.Word8.fromInt (Cake.Int.div v 281474976710656));
    set b (i + 7) (Cake.Word8.fromInt (Cake.Int.div v 72057594037927936))
  let get_int64_le b i =
    Cake.Word64.toIntSigned
      (Cake.Word64.concatAll
         (get b i)       (get b (i + 1)) (get b (i + 2)) (get b (i + 3))
         (get b (i + 4)) (get b (i + 5)) (get b (i + 6)) (get b (i + 7)))

  (* Not present in OCaml (indicated by _-prefix) *)
  let _get_float_le b i =
    Cake.Double.fromWord
      (Cake.Word64.concatAll
         (get b i)       (get b (i + 1)) (get b (i + 2)) (get b (i + 3))
         (get b (i + 4)) (get b (i + 5)) (get b (i + 6)) (get b (i + 7)))
end;;

module Pair = struct
  let compare cmpa cmpb (a1, b1) (a2, b2) =
    let ar = cmpa a1 a2 in
    if ar = 0 then cmpb b1 b2 else ar
end;;

module Int = struct
  let compare x y =
    if x < y then -1 else if x > y then 1 else 0
  let max x y = if x > y then x else y
  let to_string x = Cake.Int.toString x
end;;

module Float = struct
  type float = double
  let zero = Cake.Double.fromInt 0
  let one = Cake.Double.fromInt 1
  let minus_one = Cake.Double.fromInt ~-1
  let sqrt x = Cake.Double.sqrt x
  let abs x = Cake.Double.abs x
  let compare x y =
    if Cake.Double.(<) x y then -1
    else if Cake.Double.(>) x y then 1
    else 0
  let of_string s = match Cake.Double.fromString s with
    | None -> failwith "Float.of_string"
    | Some x -> x
  let frexp =
    let bytes = Bytes.create 16 in
    fun f ->
      let f_as_int = Cake.Word64.toInt (Cake.Double.toWord f) in
      let _ = Bytes.set_uint64_le bytes 0 f_as_int in
      let _ = Cake.Runtime.customFFI "frexp" bytes in
      (Bytes._get_float_le bytes 0, Bytes.get_int64_le bytes 8)
end;;

let frexp f = Float.frexp f;;

type float = Float.float;;

module List = struct
  let fold_left f init xs = Cake.List.foldl (fun x y -> f y x) init xs
  let fold_right f xs init = Cake.List.foldr f init xs
  let find f l = match Cake.List.find f l with
    | None -> raise Not_found
    | Some x -> x
  let nth l i =
    if i < 0 then raise (Invalid_argument "List.nth")
    else if i >= Cake.List.length l then raise (Failure "List.nth")
    else Cake.List.nth l i
  let for_all f l = Cake.List.all f l
  let iter f xs = Cake.List.app f xs
  let hd = function
    | [] -> failwith "List.hd"
    | h :: _ -> h
  let rec assoc key = function
    | [] -> raise Not_found
    | (k, v) :: rest -> if k = key then v else assoc key rest
  let rec mem_assoc key = function
    | [] -> false
    | (k, _) :: rest -> k = key || mem_assoc key rest
  let filter f l = Cake.List.filter f l
  let partition f l = Cake.List.partition f l
  let sort cmp xs = Cake.List.sort (fun x y -> cmp x y < 0) xs
  let length xs = Cake.List.length xs
  let map f xs = Cake.List.map f xs
  let rec map2 f xs ys =
    match xs, ys with
    | [], [] -> []
    | x :: xs', y :: ys' -> f x y :: map2 f xs' ys'
    | _ -> invalid_arg "map2: lists must have equal length"
  let mem a set = Cake.List.member a set
  let rev xs = Cake.List.rev xs
  let concat xss = Cake.List.concat xss
  let rev_append l1 l2 =
    let rec aux acc l =
      match l with
        [] -> acc
      | h::t -> aux (h::acc) t in
    aux l2 l1;;
  let exists f xs = Cake.List.exists f xs
  let rec compare cmp xs ys =
    match (xs, ys) with
    | ([], []) -> 0
    | ([], l2) -> -1
    | (l1, []) -> 1
    | (x::l1, y::l2) ->
       let r = cmp x y in
       if r = 0 then compare cmp l1 l2 else r
end;;

module Char = struct
  let compare c1 c2 =
    if Cake.Char.(<) c1 c2 then -1
    else if Cake.Char.(>) c1 c2 then 1
    else 0
  let code c = Cake.Char.ord c
  let chr i = try Cake.Char.chr i
    with Chr -> raise (Invalid_argument "Char.chr")
end;;

module String = struct
  let make n c =
    if n < 0 then raise (Invalid_argument "String.make")
    else Cake.String.implode (Cake.List.tabulate n (fun _ -> c))
  let sub s pos len = try Cake.String.substring s pos len
    with Subscript -> raise (Invalid_argument "String.sub")
  let get s i = try Cake.String.sub s i
    with Subscript -> raise (Invalid_argument "String.get")
  let length s = Cake.String.size s;;
  let compare x y = Candle.ordering_to_int Cake.String.compare x y
  let escaped s = Cake.String.escape_str s
  let concat sep ss = Cake.String.concatWith sep ss
  (* TODO Painful use of Word64s which are always boxed; prime candidate for
     writing in Pancake that's embedded, once that's possible. At that point,
     it should probably move to CakeML as well. *)
  (* Adapted from http://www.cse.yorku.ca/~oz/hash.html (djb2) *)
  let hash =
    let five = Cake.Word64.fromInt 5 in
    let times_33 w = (Cake.Word64.(+) (Cake.Word64.(<<) w five) w) in
    let step char hash =
      Cake.Word64.xorb (times_33 hash) (Cake.Word64.fromInt (Cake.Char.ord char)) in
    fun s -> Cake.Word64.toInt (Cake.List.foldl step (Cake.Word64.fromInt 5381) (Cake.String.explode s));;
end;;

module Array = struct
  let make n x = Cake.Array.array n x
  let length a = Cake.Array.length a
  let set a n x = try Cake.Array.update a n x
    with Subscript -> raise (Invalid_argument "Array.set")
  let get a n = try Cake.Array.sub a n
    with Subscript -> raise (Invalid_argument "Array.get")
  let fold_left f init a = Cake.Array.foldl (fun x y -> f y x) init a
  let of_list l = Cake.Array.fromList l
  let map f a =
    Cake.Array.tabulate (Cake.Array.length a) (fun i -> f (Cake.Array.sub a i))
end;;

module Printexc = struct
  let to_string (e: exn) = "TODO stub (Printexc.to_string)"
end;;

let print_string s = output_string stdout s;;
let print_endline s = output_string stdout s; output_char stdout '\n';;
let print_newline () = output_char stdout '\n';;

(* TODO Move Random module to CakeML basis. *)
module Random = struct
  (* TODO This should probably be a local in CakeML *)
  let state = ref 1;;

  let init i = state := i;;

  let bits () =
    (* Parameters permanently borrowed from glibc's stdlib/random_r.c *)
    let a = 1103515245 in
    let c = 12345 in
    let m = 2147483648 (* 2^31 *) in
    let next_s = (a * !state + c) mod m in
    state := next_s; next_s;;

  let int bound =
    if bound <= 0 || bound >= 1073741824 (* 2^30 *)
    then raise (Invalid_argument "Random.int")
    else bits () mod bound;;
end;;

module Hashtbl = struct
  type ('a, 'b) t = ('a, 'b) Cake.Hashtable.hashtable
  (* Note that we additionally need to pass in hash and order to create *)
  let create size hash order =
    Cake.Hashtable.empty size hash (Candle.int_to_ordering order)
  let find tbl x =
    match Cake.Hashtable.lookup tbl x with
    | None -> raise Not_found
    | Some y -> y
  let replace tbl x y = Cake.Hashtable.insert tbl x y
  let remove tbl x = Cake.Hashtable.delete tbl x
  let fold f tbl init =
    Cake.List.foldl (fun (x,y) acc -> f x y acc) init (Cake.Hashtable.toAscList tbl)
end;;

module Sys = struct
  let remove (s: string) = print "TODO Sys.remove (noop)\n"
  let command (s: string) =
    let slen = String.length s in
    (* slen + 1: null-terminated string; 2: status bytes *)
    let blen = Int.max 2 (slen + 1) in
    let bytes = Bytes.create blen in
    (* Avoid recomputing length by using blit_string instead of of_string *)
    let _ = Bytes.blit_string s 0 bytes 0 slen in
    let _ = Cake.Runtime.customFFI "system" bytes in
    let ret = Cake.Word8.toInt (Bytes.get bytes 0) in
    let _ =
      if 0 < ret
      then raise (Sys_error "Sys.command: no termination status for child")
      else () in
    Cake.Word8.toInt (Bytes.get bytes 1);;
  let time () =
    print_endline "TODO Sys.time (always returns 0)";
    Float.zero;;
end;;

module Filename = struct
  let get_temp_dir_name () =
    print_endline "TODO Filename.get_temp_dir_name (always returns /tmp/)";
    "/tmp/"
  let temp_file prefix suffix =
    print_endline "TODO Filename.temp_file (just concats temp dir, prefix, suffix)";
    get_temp_dir_name () ^ prefix ^ suffix

  (* Taken from OCaml stdlib/filename.ml. Licensed under LGPL.
     Where applicable, takes the Unix variants of definitions. *)
  let dir_sep = "/"
  let is_dir_sep s i = s.[i] = '/'
  let concat dirname filename =
    let l = String.length dirname in
    if l = 0 || is_dir_sep dirname (l-1)
    then dirname ^ filename
    else dirname ^ dir_sep ^ filename
end;;
