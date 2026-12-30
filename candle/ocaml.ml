(* ------------------------------------------------------------------------- *
 * Prelude
 * ------------------------------------------------------------------------- *)

(* OCaml's Stdlib, whose values are also defined at top level: a file that
   rebinds one of these names can still use it as Stdlib.x. The module is
   extended below, as its definitions need what comes between them. *)
module Stdlib = struct
  let (==) x y = Cake.Runtime.ptrEq x y
  let (!=) x y = not (Cake.Runtime.ptrEq x y)

  let ref x = Ref x

  exception Division_by_zero

  let (/) x y = if y = 0 then raise Division_by_zero else Cake.Int.quot x y
  let (mod) x y = if y = 0 then raise Division_by_zero else Cake.Int.rem x y
  let (-.) x y = Cake.Double.(-) x y
  let (+.) x y = Cake.Double.(+) x y
  let ( *.) x y = Cake.Double.( * ) x y
  let (/.) x y = Cake.Double.(/) x y
  let ( ** ) x y = Cake.Double.pow x y
  let (||) x y = x || y

  let log x = Cake.Double.ln x
  let exp x = Cake.Double.exp x
  let sqrt x = Cake.Double.sqrt x
  let infinity = 1.0 /. 0.0
  let nan = 0.0 /. 0.0
  let abs_float x = Cake.Double.abs x

  (* negint and negfloat come from repl_glue.cml: Candle syntax cannot
     write ~, and CakeML syntax cannot write ~- nor ~-. *)
  let (~-) x = negint x
  let (~-.) x = negfloat x

  let failwith msg = raise (Failure msg)

  type ('a, 'b) result = Ok of 'a | Error of 'b

  exception Sys_error of string
  exception Invalid_argument of string
  exception End_of_file
  exception Not_found
  exception Exit
end;;
include Stdlib;;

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
  | Exit -> Pretty_printer.token "Exit"
  | Division_by_zero -> Pretty_printer.token "Division_by_zero"
  | _ -> Pretty_printer.token "<exn>";;

(* Some conversions in OCaml style: *)

module Stdlib = struct
  include Stdlib

  let string_of_int n = Cake.Int.int_to_string '-' n

  let string_of_float = Cake.Double.toString

  let string_of_bool b = if b then "true" else "false"

  let int_of_string s = match Cake.Int.fromString s with
    | Some n -> n
    | None -> failwith "int_of_string"

  (* Left shifting integers. HOL Light expects these to not be bigints, so I
     suppose we can just map in and out of word64. So the bit operations work
     on 64 bits without a sign, where OCaml's work on 63 bits with a sign: a
     result that is negative in OCaml is a large positive number here (lnot 0 is
     2^64 - 1), and lsr on a negative number differs too. *)
  let (lsl) x y =
    Cake.Word64.toInt
      (Cake.Word64.(<<) (Cake.Word64.fromInt x) (Cake.Word64.fromInt y))
  let (lsr) x y =
    Cake.Word64.toInt
      (Cake.Word64.(>>) (Cake.Word64.fromInt x) (Cake.Word64.fromInt y))

  let (land) x y =
    Cake.Word64.toInt
      (Cake.Word64.andb (Cake.Word64.fromInt x) (Cake.Word64.fromInt y))
  let (lor) x y =
    Cake.Word64.toInt
      (Cake.Word64.orb (Cake.Word64.fromInt x) (Cake.Word64.fromInt y))
  let (lxor) x y =
    Cake.Word64.toInt
      (Cake.Word64.xorb (Cake.Word64.fromInt x) (Cake.Word64.fromInt y))
  let lnot x =
    Cake.Word64.toInt (Cake.Word64.notb (Cake.Word64.fromInt x))

  let abs x = if x < 0 then -x else x

  let ignore x = x; ()

  let (@@) f x = f x

  let incr r = r := !r + 1
  let decr r = r := !r - 1
  let succ n = n + 1
  let pred n = n - 1
end;;
include Stdlib;;

let pp_int n = Pretty_printer.token (string_of_int n);;

let pp_rat r =
  let n = Cake.Rat.numerator r in
  let d = Cake.Rat.denominator r in
  Pretty_printer.token (string_of_int n ^ "/" ^ string_of_int d)
;;

(* For pp_char. Unlike String.escaped, it leaves other unprintable characters
   as they are. *)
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

module Stdlib = struct
  include Stdlib

  let invalid_arg s = raise (Invalid_argument s)

  (* An input channel is a stream, the number of bytes the channel has
     delivered, once in_channel_length has read the rest of the stream that
     rest with the number of its bytes delivered so far, and whether the
     channel is closed. Reads take from the rest when there is one, else from
     the stream; on a closed channel they raise Sys_error, as OCaml's do. *)
  type in_channel =
    In_channel of Text_io.instream * int ref * (string * int ref) option ref
                  * bool ref

  let open_in name =
    try In_channel (Text_io.openIn name, ref 0, ref None, ref false)
    with Text_io.Bad_file_name ->
      raise (Sys_error (name ^ ": No such file or directory"))

  let open_in_bin = open_in

  type open_flag =
      Open_rdonly | Open_wronly | Open_append | Open_creat | Open_trunc
    | Open_excl | Open_binary | Open_text | Open_nonblock

  (* Only the flags that open_in and open_in_bin stand for: any other raises
     Invalid_argument, and opens or creates no file. The permissions are for a
     file that is created, so unused. *)
  let open_in_gen flags (perm : int) name =
    let reads f = f = Open_rdonly || f = Open_text || f = Open_binary in
    if Cake.List.all reads flags then open_in name
    else invalid_arg "open_in_gen: only for reading"

  (* Known issue: the output functions raise CakeML's Bad_file_name and InvalidFD where OCaml raises Sys_error or, closing twice, does nothing. *)
  let open_out name = Text_io.openOut name
  let open_out_bin = open_out

  let stdout = Text_io.stdOut
  let stderr = Text_io.stdErr

  let output_char oc c = Text_io.output1 oc c

  let output_string oc s = Text_io.output oc s

  let print_string s = output_string stdout s
  let print_endline s = output_string stdout s; output_char stdout '\n'
  let print_newline () = output_char stdout '\n'
  let print_int n = output_string stdout (string_of_int n)

  let int_of_char c = Cake.Char.ord c

  let close_in (In_channel (s, _, rest, closed)) =
    if !closed then () else (closed := true; rest := None; Text_io.closeIn s)

  let close_out fd = Text_io.closeOut fd

  let input_char (In_channel (s, count, rest, closed)) =
    if !closed then raise (Sys_error "Bad file descriptor") else
    match !rest with
    | Some (r, used) ->
        if !used >= Cake.String.size r then raise End_of_file
        else (let c = Cake.String.sub r !used in
              used := !used + 1; count := !count + 1; c)
    | None ->
        (match Text_io.input1 s with
         | Some c -> count := !count + 1; c
         | None -> raise End_of_file)

  (* The next line, without its newline; the last line of the input may have
     none. *)
  let input_line ic =
    let rec go acc =
      match (try Some (input_char ic) with End_of_file -> None) with
      | None -> if acc = [] then raise End_of_file else acc
      | Some '\n' -> acc
      | Some c -> go (c :: acc) in
    let started = (try Some (input_char ic) with End_of_file -> None) in
    match started with
    | None -> raise End_of_file
    | Some '\n' -> ""
    | Some c -> Cake.String.implode (Cake.List.rev (go [c]))

  (* The size of the input: the bytes delivered and the rest, which is read
     from the stream into the channel at the first call. Unlike OCaml's, which
     asks the file system, this takes time and space in the unread input. *)
  let in_channel_length (In_channel (s, count, rest, closed)) =
    if !closed then raise (Sys_error "Bad file descriptor") else
    match !rest with
    | Some (r, used) -> !count + (Cake.String.size r - !used)
    | None ->
        let r = Text_io.inputAll s in
        rest := Some (r, ref 0);
        !count + Cake.String.size r

  let really_input_string (In_channel (s, count, rest, closed)) n =
    if n < 0 then invalid_arg "really_input_string" else
    if !closed then raise (Sys_error "Bad file descriptor") else
    match !rest with
    | Some (r, used) ->
        let size = Cake.String.size r in
        if !used + n > size then
          (count := !count + (size - !used); used := size; raise End_of_file)
        else (let x = Cake.String.substring r !used n in
              used := !used + n; count := !count + n; x)
    | None ->
        let buf = Cake.Word8_array.array n (Cake.Word8.fromInt 0) in
        let rec fill off =
          if off >= n then ()
          else
            let k = Text_io.input s buf off (n - off) in
            if k = 0 then (count := !count + off; raise End_of_file)
            else fill (off + k) in
        fill 0;
        count := !count + n;
        Cake.Word8_array.substring buf 0 n

  (* There isn't really a maximal integer since we have bignums. *)
  let max_int = 2305843009213693951  (* 2^61 - 1 *)
  let float_of_int x = Cake.Double.fromInt x
  let float x = float_of_int x
  let int_of_float x = Cake.Double.toInt x
  let floor x = Cake.Double.floor x
  (* ceil x = -(floor (-x)) holds exactly in IEEE arithmetic, with -0., the
     infinities and nan. *)
  let ceil x = ~-. (floor (~-. x))
end;;
include Stdlib;;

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
  (* The eight bytes from i on, the first the least significant. *)
  let word64_le b i =
    let get i = try Cake.Word8_array.sub b i
      with Subscript -> invalid_arg "index out of bounds" in
    Cake.Word64.concatAll
      (get i)       (get (i + 1)) (get (i + 2)) (get (i + 3))
      (get (i + 4)) (get (i + 5)) (get (i + 6)) (get (i + 7))
  (* What the labelled arguments of a function were given, as candle/boot
     lowers them. *)
  type 'a labels = Labels of 'a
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
  | Match_failure ("", 0, 0) ->
      Pretty_printer.token "Match_failure (no pattern matched; Candle does not record the location)"
  | Match_failure (f, l, c) ->
      Pretty_printer.app_block "Match_failure"
        [Pretty_printer.tuple [Pretty_printer.pp_string f;
           Pretty_printer.token (string_of_int l);
           Pretty_printer.token (string_of_int c)]]
  | Lazy.Undefined -> Pretty_printer.token "Lazy.Undefined"
  | _ -> pp_exn e;;

type bytes = word8array;;

module Bytes = struct
  let length s = Cake.Word8_array.length s
  (* NOTE OCaml also raises Invalid_argument if  n > Sys.max_string_length;
       additionally, OCaml returns an uninitialized sequence with
       arbitrary bytes. *)
  let create n =
    if n < 0 then invalid_arg "Bytes.create" else
      Cake.Word8_array.array n (Cake.Word8.fromInt 0)
  let get b i = try Cake.Char.fromByte (Cake.Word8_array.sub b i)
    with Subscript -> invalid_arg "index out of bounds"
  let set b i c = try Cake.Word8_array.update b i (Cake.Word8.fromChar c)
    with Subscript -> invalid_arg "index out of bounds"
  let get_uint8 b i = try Cake.Word8.toInt (Cake.Word8_array.sub b i)
    with Subscript -> invalid_arg "index out of bounds"
  (* The low 8 bits of n are stored. *)
  let set_uint8 b i n = try Cake.Word8_array.update b i (Cake.Word8.fromInt n)
    with Subscript -> invalid_arg "index out of bounds"
  let blit_string src src_pos dst dst_pos len =
    if len < 0 || src_pos < 0 || src_pos > Cake.String.size src - len
       || dst_pos < 0 || dst_pos > length dst - len
    then invalid_arg "String.blit / Bytes.blit_string"
    else Cake.Word8_array.copyVec src src_pos len dst dst_pos
  let to_string s = Cake.Word8_array.substring s 0 (length s)
  let of_string s =
    let n = Cake.String.size s in
    let b = create n in
    blit_string s 0 b 0 n; b
  let sub_string b pos len =
    if pos < 0 || len < 0 || pos > length b - len
    then invalid_arg "String.sub / Bytes.sub"
    else Cake.Word8_array.substring b pos len
  let sub b pos len = of_string (sub_string b pos len)
  let copy b = of_string (to_string b)
  let init n f =
    let b = create n in
    Candle.for_to 0 (n - 1) (fun i -> set b i (f i)); b
  let fill b pos len c =
    if pos < 0 || len < 0 || pos > length b - len
    then invalid_arg "String.fill / Bytes.fill"
    else Candle.for_to pos (pos + len - 1) (fun i -> set b i c)

  let set_uint64_le b i v =
  (* loop-unrolling + hard-coding the divisor gives us some instruction
     level parallelism. Since Word8.fromInt = n2w, by n2w_mod we don't need to
     do an explicit mod operation. *)
    set_uint8 b i       v;
    set_uint8 b (i + 1) (Cake.Int.div v 256);
    set_uint8 b (i + 2) (Cake.Int.div v 65536);
    set_uint8 b (i + 3) (Cake.Int.div v 16777216);
    set_uint8 b (i + 4) (Cake.Int.div v 4294967296);
    set_uint8 b (i + 5) (Cake.Int.div v 1099511627776);
    set_uint8 b (i + 6) (Cake.Int.div v 281474976710656);
    set_uint8 b (i + 7) (Cake.Int.div v 72057594037927936)
  let get_int64_le b i = Cake.Word64.toIntSigned (Candle.word64_le b i)

  (* Not present in OCaml (indicated by _-prefix) *)
  let _get_float_le b i = Cake.Double.fromWord (Candle.word64_le b i)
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
  let to_string x = Cake.Int.int_to_string '-' x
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
    | None -> failwith "float_of_string"
    | Some x -> x
  let frexp =
    let bytes = Bytes.create 16 in
    fun f ->
      let f_as_int = Cake.Word64.toInt (Cake.Double.toWord f) in
      let _ = Bytes.set_uint64_le bytes 0 f_as_int in
      let _ = Cake.Runtime.customFFI "frexp" bytes in
      (Bytes._get_float_le bytes 0, Bytes.get_int64_le bytes 8)
end;;

module Stdlib = struct
  include Stdlib

  let frexp f = Float.frexp f

  (* As OCaml's ldexp: x *. 2^n, rounded once, except that n is not reduced to
     32 bits as OCaml's call to C's ldexp does, as Candle's int does not wrap.
     A finite nonzero x is m *. 2^e
     with 0.5 <= |m| < 1 (frexp), so the result is m *. 2^k, k = e + n. For
     -1074 <= k <= 1023, 2^k is a double (normal from -1022, subnormal below)
     and one product rounds it. Above 1023 the product with 2^1023 is exact and
     a second factor gives 2^k or overflows; below -1074 the result is less
     than half the least subnormal and rounds to a zero of m's sign. A nan
     comes back with its payload and the quiet bit (bit 51) set, as from C's
     ldexp. *)
  let ldexp x n =
    let w64 i = Cake.Word64.fromInt i in
    let two_pow k =
      Cake.Double.fromWord
        (if k >= ~-1022 then Cake.Word64.(<<) (w64 (k + 1023)) (w64 52)
         else Cake.Word64.(<<) (w64 1) (w64 (k + 1074))) in
    let biased = Cake.Word64.toInt
      (Cake.Word64.andb (Cake.Word64.(>>) (Cake.Double.toWord x) (w64 52))
         (w64 2047)) in
    if biased = 2047 then
      if Cake.Double.(=) x x then x
      else Cake.Double.fromWord
        (Cake.Word64.orb (Cake.Double.toWord x)
           (Cake.Word64.(<<) (w64 1) (w64 51)))
    else if Cake.Double.(=) x (Cake.Double.fromInt 0) then x
    else
      let (m, e) = frexp x in
      let k = e + n in
      if k > 1023 then
        m *. two_pow 1023 *. two_pow (if k > 2046 then 1023 else k - 1023)
      else if k < ~-1074 then m *. Cake.Double.fromInt 0
      else m *. two_pow k

  (* The fractional and the integral part, both with the sign of x. x *. 0. is
     the zero of that sign for a finite x, and 1. /. x for an infinite one. *)
  let modf x =
    let i = if Cake.Double.(<) x 0.0 then ceil x else floor x in
    if not (Cake.Double.(=) i x) then (x -. i, i)
    else if Cake.Double.(=) (abs_float x) infinity then (1.0 /. x, x)
    else (x *. 0.0, x)

  (* log (1 + x), accurate also for a small x. The last digits can differ from
     OCaml's, which calls C's log1p. With u the rounded 1 + x, the quotient
     x / (u - 1) corrects log u for the rounding. *)
  let log1p x =
    let u = 1.0 +. x in
    if Cake.Double.(=) u 1.0 then x
    else if Cake.Double.(=) u x then log x
    else log u *. (x /. (u -. 1.0))
end;;
include Stdlib;;

module Float = struct
  include Float
  let modf x = Stdlib.modf x
  let log1p x = Stdlib.log1p x
end;;

type float = Float.float;;

module List = struct
  let fold_left f init xs = Cake.List.foldl (fun x y -> f y x) init xs
  let fold_right f xs init = Cake.List.foldr f init xs
  let find f l = match Cake.List.find f l with
    | None -> raise Not_found
    | Some x -> x
  let find_opt f l = Cake.List.find f l
  let nth l i =
    if i < 0 then raise (Invalid_argument "List.nth")
    else if i >= Cake.List.length l then raise (Failure "nth")
    else Cake.List.nth l i
  let for_all f l = Cake.List.all f l
  let iter f xs = Cake.List.app f xs
  let iteri f xs = Cake.List.foldli (fun i x () -> f i x) () xs
  let hd = function
    | [] -> failwith "hd"
    | h :: _ -> h
  let tl = function
    | [] -> failwith "tl"
    | _ :: t -> t
  let rec assoc key = function
    | [] -> raise Not_found
    | (k, v) :: rest -> if k = key then v else assoc key rest
  let rec assq key = function
    | [] -> raise Not_found
    | (k, v) :: rest -> if k == key then v else assq key rest
  let rec mem_assoc key = function
    | [] -> false
    | (k, _) :: rest -> k = key || mem_assoc key rest
  let rec remove_assoc key = function
    | [] -> []
    | (k, v) :: l -> if k = key then l else (k, v) :: remove_assoc key l
  let filter f l = Cake.List.filter f l
  let filteri p l =
    Cake.List.rev
      (Cake.List.foldli (fun i x acc -> if p i x then x :: acc else acc) [] l)
  let filter_map f l = Cake.List.mapPartial f l
  let partition f l = Cake.List.partition f l
  let sort cmp xs = Cake.List.sort (fun x y -> cmp x y <= 0) xs
  let stable_sort cmp xs = sort cmp xs
  let fast_sort cmp xs = sort cmp xs
  let length xs = Cake.List.length xs
  let map f xs = Cake.List.map f xs
  (* If the lengths differ, f is applied to every pair of elements before
     Invalid_argument is raised. OCaml's can raise it one pair sooner. *)
  let rec map2 f xs ys =
    match xs, ys with
    | [], [] -> []
    | x :: xs', y :: ys' -> let z = f x y in z :: map2 f xs' ys'
    | _ -> invalid_arg "List.map2"
  let rec iter2 f xs ys =
    match xs, ys with
    | [], [] -> ()
    | x :: xs', y :: ys' -> f x y; iter2 f xs' ys'
    | _ -> invalid_arg "List.iter2"
  let init n f =
    if n < 0 then invalid_arg "List.init" else Cake.List.tabulate n f
  let mapi f l = Cake.List.mapi f l
  let rec fold_left2 f acc l1 l2 =
    match l1, l2 with
    | [], [] -> acc
    | a :: l1', b :: l2' -> fold_left2 f (f acc a b) l1' l2'
    | _ -> invalid_arg "List.fold_left2"
  let rec for_all2 p l1 l2 =
    match l1, l2 with
    | [], [] -> true
    | a :: l1', b :: l2' -> p a b && for_all2 p l1' l2'
    | _ -> invalid_arg "List.for_all2"
  let rec exists2 p l1 l2 =
    match l1, l2 with
    | [], [] -> false
    | a :: l1', b :: l2' -> p a b || exists2 p l1' l2'
    | _ -> invalid_arg "List.exists2"
  let mem a set = Cake.List.member a set
  let memq a set = Cake.List.exists (fun x -> x == a) set
  let rev xs = Cake.List.rev xs
  let concat xss = Cake.List.concat xss
  let flatten xss = Cake.List.concat xss
  let concat_map f l = concat (map f l)
  let combine xs ys =
    if length xs = length ys then Cake.List.zip (xs, ys)
    else invalid_arg "List.combine"
  let rev_append l1 l2 =
    let rec aux acc l =
      match l with
        [] -> acc
      | h::t -> aux (h::acc) t in
    aux l2 l1;;
  let rev_map f l = Cake.List.mapRev f l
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
    if n < 0 then raise (Invalid_argument "Bytes.create")
    else Cake.String.implode (Cake.List.tabulate n (fun _ -> c))
  let sub s pos len = try Cake.String.substring s pos len
    with Subscript -> raise (Invalid_argument "String.sub / Bytes.sub")
  let get s i = try Cake.String.sub s i
    with Subscript -> raise (Invalid_argument "index out of bounds")
  let length s = Cake.String.size s;;
  let compare x y = Candle.ordering_to_int Cake.String.compare x y
  let escaped s =
    let plain c =
      let n = Char.code c in
      32 <= n && n <= 126 && c <> '"' && c <> '\\' in
    let digit n = Cake.String.str (Char.chr (48 + n)) in
    let esc c =
      match c with
      | '"' -> "\\\""
      | '\\' -> "\\\\"
      | '\n' -> "\\n"
      | '\t' -> "\\t"
      | '\r' -> "\\r"
      | '\b' -> "\\b"
      | _ ->
          if plain c then Cake.String.str c
          else
            let n = Char.code c in
            "\\" ^ digit (n / 100) ^ digit (n / 10 mod 10) ^ digit (n mod 10) in
    let cs = Cake.String.explode s in
    if Cake.List.all plain cs then s
    else Cake.String.concat (Cake.List.map esc cs)
  (* Checks the index too, where OCaml leaves a wrong one undefined. *)
  let unsafe_get s i = get s i
  let concat sep ss = Cake.String.concatWith sep ss
  let split_on_char c s = Cake.String.fields (fun d -> d = c) s
  (* Not Cake.String.translate, which applies f to the last character first. *)
  let map f s = Cake.String.implode (Cake.List.map f (Cake.String.explode s))
  let iter f s = Cake.List.app f (Cake.String.explode s)
  (* Also removes vertical tabs, which OCaml's keeps. *)
  let trim s =
    match Cake.String.findi (fun c -> not (Cake.Char.isSpace c)) 0 s with
    | None -> ""
    | Some i ->
        let rec last j =
          if Cake.Char.isSpace (Cake.String.sub s j) then last (j - 1) else j in
        Cake.String.substring s i (last (Cake.String.size s - 1) - i + 1)
  let uppercase_ascii s =
    let up c = let n = Cake.Char.ord c in
      if n >= 97 && n <= 122 then Cake.Char.chr (n - 32) else c in
    Cake.String.implode (Cake.List.map up (Cake.String.explode s))
  let lowercase_ascii s =
    let low c = let n = Cake.Char.ord c in
      if n >= 65 && n <= 90 then Cake.Char.chr (n + 32) else c in
    Cake.String.implode (Cake.List.map low (Cake.String.explode s))
  let for_all p s = Cake.List.all p (Cake.String.explode s)
  (* Searches for a character, with OCaml's exceptions: Not_found when it is
     absent, Invalid_argument when the start is not a position of the
     string. Forward searches use CakeML's String.findi. *)
  let index_from_opt s i c =
    if i < 0 || i > Cake.String.size s
    then raise (Invalid_argument "String.index_from_opt / Bytes.index_from_opt")
    else Cake.String.findi (fun d -> d = c) i s
  let index_from s i c =
    if i < 0 || i > Cake.String.size s
    then raise (Invalid_argument "String.index_from / Bytes.index_from")
    else match Cake.String.findi (fun d -> d = c) i s with
      | Some j -> j
      | None -> raise Not_found
  let index_opt s c = Cake.String.findi (fun d -> d = c) 0 s
  let index s c = match index_opt s c with
    | Some j -> j
    | None -> raise Not_found
  let rindex_from_opt s i c =
    if i < -1 || i >= Cake.String.size s
    then raise (Invalid_argument "String.rindex_from_opt / Bytes.rindex_from_opt")
    else
      let rec back j =
        if j < 0 then None
        else if Cake.String.sub s j = c then Some j
        else back (j - 1) in
      back i
  let rindex_from s i c =
    if i < -1 || i >= Cake.String.size s
    then raise (Invalid_argument "String.rindex_from / Bytes.rindex_from")
    else match rindex_from_opt s i c with
      | Some j -> j
      | None -> raise Not_found
  let rindex_opt s c = rindex_from_opt s (Cake.String.size s - 1) c
  let rindex s c = match rindex_opt s c with
    | Some j -> j
    | None -> raise Not_found
  let contains_from s i c =
    if i < 0 || i > Cake.String.size s
    then raise (Invalid_argument "String.contains_from / Bytes.contains_from")
    else Cake.String.findi (fun d -> d = c) i s <> None
  let contains s c = index_opt s c <> None
  let rcontains_from s i c =
    if i < 0 || i >= Cake.String.size s
    then raise (Invalid_argument "String.rcontains_from / Bytes.rcontains_from")
    else rindex_from_opt s i c <> None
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
  let make n x =
    if n < 0 then raise (Invalid_argument "Array.make") else Cake.Array.array n x
  let length a = Cake.Array.length a
  let set a n x = try Cake.Array.update a n x
    with Subscript -> raise (Invalid_argument "index out of bounds")
  let get a n = try Cake.Array.sub a n
    with Subscript -> raise (Invalid_argument "index out of bounds")
  (* These two check the index too, where OCaml leaves a wrong one undefined. *)
  let unsafe_get a n = get a n
  let unsafe_set a n x = set a n x
  let fold_left f init a = Cake.Array.foldl (fun x y -> f y x) init a
  let fold_right f a init = Cake.Array.foldr f init a
  let of_list l = Cake.Array.fromList l
  let map f a =
    Cake.Array.tabulate (Cake.Array.length a) (fun i -> f (Cake.Array.sub a i))
  let mapi f a =
    Cake.Array.tabulate (Cake.Array.length a) (fun i -> f i (Cake.Array.sub a i))
  let sub a pos len =
    if pos < 0 || len < 0 || pos > Cake.Array.length a - len
    then raise (Invalid_argument "Array.sub")
    else Cake.Array.tabulate len (fun i -> Cake.Array.sub a (pos + i))
  let init n f =
    if n < 0 then raise (Invalid_argument "Array.init")
    else Cake.Array.tabulate n f
  let copy a = init (length a) (fun i -> Cake.Array.sub a i)
  let append a b =
    let n = length a in
    init (n + length b)
      (fun i -> if i < n then Cake.Array.sub a i else Cake.Array.sub b (i - n))
  let iteri f a = Cake.Array.appi f a
  let iter f a = Cake.Array.app f a
  (* The exceptions, and one shared array for rows of length 0, are OCaml
     5.5.2's. *)
  let make_matrix n m x =
    if m < 0 then raise (Invalid_argument "Array.make_matrix")
    else if n < 0 then raise (Invalid_argument "Array.make")
    else if m = 0 then make n (Cake.Array.fromList [])
    else init n (fun _ -> make m x)
  let for_all p a = Cake.Array.all p a
  let to_list a = Cake.Array.foldr (fun x l -> x :: l) [] a
  let concat l = of_list (Cake.List.concat (Cake.List.map to_list l))
  let stable_sort cmp a =
    let sorted = of_list (List.stable_sort cmp (to_list a)) in
    Cake.Array.copy sorted a 0
  (* Elements that compare equal keep their order, which OCaml's sort need not
     do, and the sort takes space in the length of a. *)
  let sort cmp a = stable_sort cmp a
  let fast_sort cmp a = stable_sort cmp a
  let fill a ofs len x =
    if ofs < 0 || len < 0 || ofs > Cake.Array.length a - len
    then raise (Invalid_argument "Array.fill")
    else
      let rec go i = if i < ofs + len then (Cake.Array.update a i x; go (i + 1)) in
      go ofs
  let blit src sp dst dp len =
    if len < 0 || sp < 0 || sp > Cake.Array.length src - len
       || dp < 0 || dp > Cake.Array.length dst - len
    then raise (Invalid_argument "Array.blit")
    else Cake.Array.copySlice src sp len dst dp
end;;

module Printexc = struct
  (* The text the REPL prints for e: Failure "x", where OCaml's is Failure("x").
     An exception that pp_exn above does not know gives "<exn>". *)
  let to_string e =
    Cake.String.concat (append (Pretty_printer.toAppList (pp_exn e)))
end;;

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

(* A map ordered by compare from each key to its bindings, most recent
   first, and the number of bindings. A key may be any value except a
   reference, an array, a Bytes, an exception, a function, the float -0.0 or
   nan, or a value containing one. Iteration order is compare's, not
   OCaml's. Hashtbl.hash is not defined. *)
module Hashtbl = struct
  type ('a, 'b) t = Hashtbl of ('a, 'b list) Cake.Map.map ref * int ref
  let _empty () = Cake.Map.empty (Candle.int_to_ordering compare)
  let create (n: int) = Hashtbl (ref (_empty ()), ref 0)
  let clear (Hashtbl (m, n)) = m := _empty (); n := 0
  let reset tbl = clear tbl
  let copy (Hashtbl (m, n)) = Hashtbl (ref !m, ref !n)
  let find_all (Hashtbl (m, _)) k =
    match Cake.Map.lookup !m k with None -> [] | Some vs -> vs
  let find tbl k =
    match find_all tbl k with [] -> raise Not_found | v :: _ -> v
  let find_opt tbl k =
    match find_all tbl k with [] -> None | v :: _ -> Some v
  let mem (Hashtbl (m, _)) k = Cake.Map.member k !m
  let add (Hashtbl (m, n) as tbl) k v =
    m := Cake.Map.insert !m k (v :: find_all tbl k); n := !n + 1
  let replace (Hashtbl (m, n) as tbl) k v =
    match find_all tbl k with
    | [] -> m := Cake.Map.insert !m k [v]; n := !n + 1
    | _ :: rest -> m := Cake.Map.insert !m k (v :: rest)
  let remove (Hashtbl (m, n) as tbl) k =
    match find_all tbl k with
    | [] -> ()
    | [_] -> m := Cake.Map.delete !m k; n := !n - 1
    | _ :: rest -> m := Cake.Map.insert !m k rest; n := !n - 1
  let fold f (Hashtbl (m, _)) init =
    Cake.Map.foldrWithKey
      (fun k vs acc -> Cake.List.foldl (fun v a -> f k v a) acc vs) init !m
  let iter f tbl = fold (fun k v () -> f k v) tbl ()
  let length (Hashtbl (_, n)) = !n
end;;

module Sys = struct
  (* Candle cannot delete a file: every call does nothing and leaves the file
     in place. *)
  let remove (s: string) = print "TODO Sys.remove (noop)\n"
  let command (s: string) =
    let slen = String.length s in
    (* slen + 1: null-terminated string; 2: status bytes *)
    let blen = Int.max 2 (slen + 1) in
    let bytes = Bytes.create blen in
    (* Avoid recomputing length by using blit_string instead of of_string *)
    let _ = Bytes.blit_string s 0 bytes 0 slen in
    let _ = Cake.Runtime.customFFI "system" bytes in
    let ret = Bytes.get_uint8 bytes 0 in
    let _ =
      if 0 < ret
      then raise (Sys_error "Sys.command: no termination status for child")
      else () in
    Bytes.get_uint8 bytes 1;;
  (* dummy *)
  let time () : float = 0.0;;
  (* dummy *)
  let getenv (s: string) : string = raise Not_found;;
  (* Candle cannot list a directory: every call raises. *)
  let readdir (d: string) : string array =
    raise (Sys_error ("Sys.readdir: not available: " ^ d));;
  (* Candle's runtime always traps Ctrl-C, which raises Interrupt where the
     running code polls for it. *)
  let catch_break b =
    if b then () else failwith "Sys.catch_break false is not supported"
end;;

(* The contents are the strings added, most recent first, and their total
   length; contents joins them and keeps the result as the only string. *)
module Buffer = struct
  type t = Buffer of string list ref * int ref
  let create (n: int) = Buffer (ref [], ref 0)
  let contents (Buffer (ss, _)) =
    let s = Cake.String.concat (Cake.List.rev !ss) in
    ss := [s]; s
  let length (Buffer (_, n)) = !n
  let clear (Buffer (ss, n)) = ss := []; n := 0
  let reset b = clear b
  let add_string (Buffer (ss, n)) s =
    ss := s :: !ss; n := !n + Cake.String.size s
  let add_char b c = add_string b (Cake.String.str c)
end;;

(* The parameters are recorded and returned, but have no effect. The
   defaults are those of OCaml 5.5.2. compact runs a full collection;
   CakeML's collector copies, so the heap is compacted. *)
module Gc = struct
  type control =
    { minor_heap_size : int;
      major_heap_increment : int;
      space_overhead : int;
      verbose : int;
      max_overhead : int;
      stack_limit : int;
      allocation_policy : int;
      window_size : int;
      custom_major_ratio : int;
      custom_minor_ratio : int;
      custom_minor_max_size : int }
  let _params =
    ref { minor_heap_size = 262144; major_heap_increment = 0;
          space_overhead = 120; verbose = 0; max_overhead = 0;
          stack_limit = 134217728; allocation_policy = 0; window_size = 0;
          custom_major_ratio = 44; custom_minor_ratio = 100;
          custom_minor_max_size = 70000 }
  let get () = !_params
  let set c = _params := c
  let compact () = Cake.Runtime.fullGC ()
end;;

module Stdlib = struct
  include Stdlib

  (* The polymorphic comparisons, from compare, CakeML's primitive comparison.
     Its order agrees with OCaml's on int, string, char, bool and unit, on
     tuples, lists and options of these, and on datatypes built from these
     (without record arguments); hol_type, term and thm qualify. It differs on
     floats and nums. Each right-hand side uses the integer comparison it
     replaces. *)
  let (<) x y = compare x y < 0
  let (<=) x y = compare x y <= 0
  let (>) x y = compare x y > 0
  let (>=) x y = compare x y >= 0
  let min x y = if x <= y then x else y
  let max x y = if x >= y then x else y

  (* If the input ends early, b is not changed. *)
  let really_input ic b pos len =
    if pos < 0 || len < 0 || pos > Bytes.length b - len
    then invalid_arg "really_input"
    else Bytes.blit_string (really_input_string ic len) 0 b pos len
end;;
include Stdlib;;

module Candle = struct
  include Candle

  (* Operations of OCaml's Map.S over CakeML's Map. A map carries its key
     order and None is the empty map, so a functor application Map.Make(K)
     becomes a struct that includes Candle.Map_make and binds
       type 'a t = (K.t, 'a) Candle.Map_make.map
       let empty = Candle.Map_make.Map (K.compare, None)
     Operations on two maps require both to have the same order, as maps from
     one functor application do. Operations not listed here are not defined. *)
  module Map_make = struct
    type ('k, 'a) map = Map of ('k -> 'k -> int) * ('k, 'a) Cake.Map.map option

    let _make cmp t = if Cake.Map.null t then Map (cmp, None) else Map (cmp, Some t)
    let _tree (Map (cmp, t)) =
      match t with
      | Some t -> t
      | None -> Cake.Map.empty (Candle.int_to_ordering cmp)

    let is_empty (Map (_, t)) = match t with None -> true | Some _ -> false
    let cardinal (Map (_, t)) = match t with None -> 0 | Some t -> Cake.Map.size t
    let find_opt x (Map (_, t)) =
      match t with None -> None | Some t -> Cake.Map.lookup t x
    let find x m =
      match find_opt x m with Some d -> d | None -> raise Not_found
    let mem x (Map (_, t)) =
      match t with None -> false | Some t -> Cake.Map.member x t
    let add x data (Map (cmp, _) as m) =
      match find_opt x m with
      | Some d when d == data -> m
      | _ -> Map (cmp, Some (Cake.Map.insert (_tree m) x data))
    let remove x (Map (cmp, t) as m) =
      match t with
      | Some t when Cake.Map.member x t -> _make cmp (Cake.Map.delete t x)
      | _ -> m
    let bindings (Map (_, t)) =
      match t with None -> [] | Some t -> Cake.Map.toAscList t
    let union f m1 m2 =
      let merge_in acc (k, v) combine =
        match find_opt k acc with
        | None -> add k v acc
        | Some w ->
            (match combine k w v with
             | None -> remove k acc
             | Some d -> add k d acc) in
      if cardinal m2 <= cardinal m1 then
        List.fold_left (fun acc kv -> merge_in acc kv f) m1 (bindings m2)
      else
        List.fold_left (fun acc kv -> merge_in acc kv (fun k v1 v2 -> f k v2 v1))
          m2 (bindings m1)
    let fold f m acc =
      List.fold_left (fun acc (k, v) -> f k v acc) acc (bindings m)
    let filter p (Map (cmp, _) as m) =
      let m' = fold (fun k v acc -> if p k v then add k v acc else acc) m (Map (cmp, None)) in
      if cardinal m' = cardinal m then m else m'
    let map f (Map (cmp, _) as m) =
      fold (fun k v acc -> add k (f v) acc) m (Map (cmp, None))
    let exists p (Map (_, t)) =
      match t with None -> false | Some t -> Cake.Map.exists p t
    let for_all p (Map (_, t)) =
      match t with None -> true | Some t -> Cake.Map.all p t
    let merge f (Map (cmp, _) as m1) m2 =
      let rec keys l1 l2 =
        match l1, l2 with
        | [], l -> List.map fst l
        | l, [] -> List.map fst l
        | (k1, _) :: r1, (k2, _) :: r2 ->
            let c = cmp k1 k2 in
            if c < 0 then k1 :: keys r1 l2
            else if c > 0 then k2 :: keys l1 r2
            else k1 :: keys r1 r2 in
      List.fold_left (fun acc k ->
          match f k (find_opt k m1) (find_opt k m2) with
          | Some d -> add k d acc
          | None -> acc)
        (Map (cmp, None)) (keys (bindings m1) (bindings m2))
  end

  (* Operations of OCaml's Set.S, as Map_make with unit data; a functor
     application Set.Make(K) becomes a struct that includes Candle.Set_make
     and binds
       type t = K.t Candle.Set_make.set
       let empty = Candle.Set_make.empty_with K.compare
     Operations on two sets require both to have the same order. choose gives
     the least element, and compare orders sets lexicographically by their
     elements in increasing order. Operations not listed here are not
     defined. *)
  module Set_make = struct
    type 'k set = Set of ('k, unit) Map_make.map

    let empty_with cmp = Set (Map_make.Map (cmp, None))
    let is_empty (Set m) = Map_make.is_empty m
    let cardinal (Set m) = Map_make.cardinal m
    let mem x (Set m) = Map_make.mem x m
    let add x (Set m as s) = if Map_make.mem x m then s else Set (Map_make.add x () m)
    let remove x (Set m as s) = if Map_make.mem x m then Set (Map_make.remove x m) else s
    let elements (Set m) = List.map fst (Map_make.bindings m)
    let fold f s acc = List.fold_left (fun acc x -> f x acc) acc (elements s)
    let exists p s = List.exists p (elements s)
    let for_all p s = List.for_all p (elements s)
    let union (Set m1) (Set m2) = Set (Map_make.union (fun _ _ _ -> Some ()) m1 m2)
    let filter p (Set m as s) =
      let m' = Map_make.filter (fun x _ -> p x) m in
      if m' == m then s else Set m'
    let inter s1 s2 = filter (fun x -> mem x s2) s1
    let diff s1 s2 = filter (fun x -> not (mem x s2)) s1
    let subset s1 s2 = for_all (fun x -> mem x s2) s1
    let choose s = match elements s with x :: _ -> x | [] -> raise Not_found
    let compare (Set (Map_make.Map (cmp, _)) as s1) s2 =
      let rec lex l1 l2 =
        match l1, l2 with
        | [], [] -> 0
        | [], _ -> -1
        | _, [] -> 1
        | x :: r1, y :: r2 -> let c = cmp x y in if c <> 0 then c else lex r1 r2 in
      lex (elements s1) (elements s2)
    let equal s1 s2 = compare s1 s2 = 0
  end

  (* lib.ml's func over CakeML's Map. Ordered by the reverse of compare, so
     that foldrWithKey visits keys in increasing order. The empty function is
     always Empty; otherwise equal functions may differ under =. *)
  module Func = struct
    type ('a, 'b) func = Empty | Func of ('a, 'b) Cake.Map.map

    let _make m = if Cake.Map.null m then Empty else Func m

    let undefined = Empty
    let is_undefined f = match f with Empty -> true | Func _ -> false

    let mapf f t = match t with Empty -> Empty | Func m -> Func (Cake.Map.map f m)

    let foldl f a t =
      match t with
      | Empty -> a
      | Func m -> Cake.Map.foldrWithKey (fun x y a -> f a x y) a m
    let foldr f t a =
      match t with
      | Empty -> a
      | Func m -> List.fold_left (fun a (x, y) -> f x y a) a (Cake.Map.toAscList m)

    let graph f = foldr (fun x y a -> (x, y) :: a) f []
    let dom f = foldr (fun x y a -> x :: a) f []
    (* The values, sorted without duplicates, as lib.ml's setify gives. *)
    let ran f =
      let rec uniq l =
        match l with
        | x :: (y :: _ as t) -> if compare x y = 0 then uniq t else x :: uniq t
        | _ -> l in
      uniq (List.sort compare (foldl (fun a x y -> y :: a) [] f))

    let applyd f d x =
      match f with
      | Empty -> d x
      | Func m -> (match Cake.Map.lookup m x with Some y -> y | None -> d x)
    let apply f = applyd f (fun x -> failwith "apply")
    let tryapplyd f a d = applyd f (fun x -> d) a
    let defined f x = match f with Empty -> false | Func m -> Cake.Map.member x m

    let undefine x t =
      match t with
      | Func m when Cake.Map.member x m -> _make (Cake.Map.delete m x)
      | _ -> t

    let (|->) x y t =
      match t with
      | Empty -> Func (Cake.Map.singleton (fun a b -> Candle.int_to_ordering compare b a) x y)
      | Func m -> Func (Cake.Map.insert m x y)

    (* Folds the smaller map into the larger; op takes t1's value first. *)
    let combine op z t1 t2 =
      match t1, t2 with
      | Empty, _ -> t2
      | _, Empty -> t1
      | Func m1, Func m2 ->
          let into left_first m x y =
            match Cake.Map.lookup m x with
            | None -> Cake.Map.insert m x y
            | Some y' ->
                let v = if left_first then op y y' else op y' y in
                if z v then Cake.Map.delete m x else Cake.Map.insert m x v in
          if Cake.Map.size m2 <= Cake.Map.size m1
          then _make (Cake.Map.foldrWithKey (fun x y m -> into false m x y) m1 m2)
          else _make (Cake.Map.foldrWithKey (fun x y m -> into true m x y) m2 m1)

    let (|=>) x y = (x |-> y) undefined

    (* The least key; the exception stops the fold there. *)
    exception Func_chosen
    let choose t =
      match t with
      | Empty -> failwith "choose: completely undefined function"
      | Func m ->
          let r = ref None in
          (try Cake.Map.foldrWithKey (fun x y () -> r := Some (x, y); raise Func_chosen) () m
           with Func_chosen -> ());
          (match !r with
           | Some xy -> xy
           | None -> failwith "choose: completely undefined function")
  end
end;;

module Candle = struct
  include Candle

  (* Whether the file s can be opened for reading. *)
  let file_readable s =
    try close_in (open_in s); true with Sys_error _ -> false

  (* The names Filename.temp_file tries, from a state of its own, apart from
     Random's. The state is not seeded, so every process tries the same
     names in the same order. *)
  let temp_name_state = ref 0
  let next_temp_name prefix suffix =
    temp_name_state := (!temp_name_state * 1103515245 + 12345) mod 2147483648;
    let digit d = Cake.String.str (Cake.String.sub "0123456789abcdef" d) in
    let rec hex k n acc =
      if k = 0 then acc else hex (k - 1) (n / 16) (digit (n mod 16) ^ acc) in
    prefix ^ hex 6 (!temp_name_state / 128) "" ^ suffix

  (* x with p digits after the point, as printf's %.pf: the exact binary
     value of x, rounded to nearest with ties to even. *)
  let format_fixed p x =
    let w = Cake.Double.toWord x in
    let bits k n = Cake.Word64.toInt (Cake.Word64.andb
      (Cake.Word64.(>>) w (Cake.Word64.fromInt k)) (Cake.Word64.fromInt n)) in
    let neg = bits 63 1 = 1 and e = bits 52 2047
    and f = bits 0 4503599627370495 in
    if e = 2047 then (if neg then "-" else "") ^ (if f <> 0 then "nan" else "inf")
    else
      let rec pow b k = if k = 0 then 1 else b * pow b (k - 1) in
      let m = if e = 0 then f else f + 4503599627370496 in
      let ex = (if e = 0 then 1 else e) - 1075 in
      let scaled = m * pow 10 p in
      let n =
        if ex >= 0 then scaled * pow 2 ex
        else
          let d = pow 2 (0 - ex) in
          let q = scaled / d and r = scaled mod d in
          if 2 * r > d || (2 * r = d && q mod 2 = 1) then q + 1 else q in
      let unit = pow 10 p in
      let fp = string_of_int (n mod unit) in
      (if neg then "-" else "") ^ string_of_int (n / unit) ^
      (if p = 0 then ""
       else "." ^ String.make (p - String.length fp) '0' ^ fp)
end;;

module Filename = struct
  let is_relative s = String.length s = 0 || String.get s 0 <> '/'
  let concat dir file =
    let n = String.length dir in
    if n = 0 || String.get dir (n - 1) = '/' then dir ^ file
    else dir ^ "/" ^ file
  (* The last component; slashes at the end do not count. *)
  let basename s =
    let rec last i =
      if i >= 0 && String.get s i = '/' then last (i - 1) else i in
    let rec first i =
      if i > 0 && String.get s (i - 1) <> '/' then first (i - 1) else i in
    if s = "" then "."
    else
      let e = last (String.length s - 1) in
      if e < 0 then "/"
      else let b = first e in String.sub s b (e + 1 - b)
  (* The extension starts at the last period of the last component, provided
     a character other than a period comes before it there. *)
  let remove_extension s =
    let rec dot i =
      if i < 0 || String.get s i = '/' then None
      else if String.get s i = '.' then Some i
      else dot (i - 1) in
    let rec named i =
      i >= 0 && String.get s i <> '/' &&
      (String.get s i <> '.' || named (i - 1)) in
    match dot (String.length s - 1) with
    | Some i when named (i - 1) -> String.sub s 0 i
    | _ -> s
  (* Creates the file in /tmp whatever TMPDIR says, by a check and then a
     non-exclusive creation, with open_out's permissions. *)
  let temp_file prefix suffix =
    let rec attempt k =
      if k >= 1000 then
        raise (Sys_error "Filename.temp_file: cannot create a file in /tmp")
      else
        let name = concat "/tmp" (Candle.next_temp_name prefix suffix) in
        if Candle.file_readable name then attempt (k + 1)
        else
          (try close_out (open_out name); name
           with Text_io.Bad_file_name -> attempt (k + 1)) in
    attempt 0
end;;

(* CakeML's own values. They are not included at top level, where they are
   defined already. *)
module Stdlib = struct
  include Stdlib

  let compare x y = compare x y
  let (=) x y = x = y
  let (<>) x y = x <> y
  let not b = not b
  let (+) x y = x + y
  let (-) x y = x - y
  let ( * ) x y = x * y
  let (^) s t = s ^ t
  let (@) l m = l @ m
  let fst p = fst p
  let snd p = snd p
  let (!) r = !r
  let (:=) r x = r := x
end;;
