(* This is an implementation of the pretty printer from L.C. Paulson's
   ML for the working programmer. The printer has been extended to support
   different kinds of 'blocks' with behavior that correspond to those supported
   by the OCaml Format library:

   - Within a (horizontal) hblock, break hints never split the line,
   - within a (vertical) vblock, break hints always split the line,
   - within a (horizontal/vertical) hvblock, break hints split the line when
     the block does not fit on the current line,
   - within a compacting block (the standard block), a break hint never splits
     the line unless there is no more space on the current line.

   (I think the blocks are slightly broken at the moment.)

   Additionally, we keep track of the "logical" size of a string. This is useful
   when one wants to print ANSI escape codes (for example for color) which
   should have size 0.
 *)

module App_list = struct

  let append l r =
    match l, r with
    | _, Nil -> l
    | Nil, _ -> r
    | _, _ -> Append (l, r) ;;

  let list = function
    | [] -> Nil
    | xs -> List xs ;;

  let empty = Nil;;

  let rec map f l =
    match l with
    | Nil -> Nil
    | List xs -> List (Cake.List.map f xs)
    | Append (l, r) -> Append (map f l, map f r) ;;

  let rec iter f l =
    match l with
    | Nil -> ()
    | List xs -> Cake.List.app f xs
    | Append (l, r) ->
        iter f l;
        iter f r
  ;;

  let rec to_list l =
    match l with
    | Nil -> []
    | List xs -> xs
    | Append (l, r) -> to_list l @ to_list r ;;

  let rec concat_aux sofar l =
    match l with
    | Nil -> sofar
    | List xs -> Cake.String.concat xs :: sofar
    | Append (l, r) -> concat_aux (concat_aux sofar r) l ;;

  let concat l = Cake.String.concat (concat_aux [] l) ;;

end;; (* struct *)

module Pretty_core = struct

  type block_type =
    | Horizontal
    | Vertical
    | Horizontal_vertical
    | Compacting
  ;;

  type token =
      | Block of block_type * token list * int * int
      | String of string * int  (* (content, length) *)
      | Break of int * int
      | Newline
  ;;

  let rec breakdist after = function
    | [] -> after
    | t :: es ->
        match t with
        | Block (_, _, _, len) -> len + breakdist after es
        | String (_, len) -> len + breakdist after es
        | Break _ | Newline -> 0
  ;;

  let print margin tok =
    let space = ref margin in
    let blanks n =
      space := !space - n;
      App_list.list (Cake.List.tabulate n (fun _ -> " ")) in
    let newline () =
      space := margin;
      App_list.list ["\n"] in
    let break_line offset width =
      let out1 = newline () in
      let out2 = blanks (offset + margin - width) in
      App_list.append out1 out2 in
    let rec printing block_type blockspace after toks =
      match toks with
      | [] -> App_list.empty
      | tok::es ->
          let out1 =
            match tok with
            | Block (typ, bes, indent, len) ->
                printing typ (!space - indent) (breakdist after es) bes
            | String (s, len) ->
                space := !space - len;
                App_list.list [s]
            | Break (len, offset) -> (* Depends on the block type: *)
                begin
                  match block_type with
                  (* Never split the line at this level *)
                  | Horizontal -> blanks len
                  (* Always split the line at this level *)
                  | Vertical -> break_line offset blockspace
                  (* Behavior depends on width *)
                  | Compacting (* TODO: Not faithful to format.ml *)
                  | Horizontal_vertical ->
                      if len + breakdist after es <= !space
                      then blanks len
                      else break_line offset blockspace
                end
            | Newline -> newline () in
          let out2 = printing block_type blockspace after es in
          App_list.append out1 out2 in
    printing Compacting margin 0 [tok]
  ;;

  let string s len = String (s, len)
  ;;

  let break l i = Break (l, i)
  ;;

  let space = Break (1, 0)
  ;;

  let newline = Newline
  ;;

  let mk_block =
    let length =
      function
      | Block (_, _, _, len) -> len
      | String (_, len) -> len
      | Break (len, _) -> len
      | Newline -> 0 in
    let sum = Cake.List.foldl (fun t s -> s + length t) 0 in
    fun typ indent toks -> Block (typ, toks, indent, sum toks)
  ;;

  let mk_block typ indent toks =
    mk_block typ indent toks;;

  let block = mk_block Compacting
  ;;

  let hblock = mk_block Horizontal 0
  ;;

  let vblock = mk_block Vertical
  ;;

  let hvblock = mk_block Horizontal_vertical
  ;;

end;; (* struct *)

module Pretty_imp = struct

  type block_type =
    | H_block
    | V_block
    | Hv_block
    | C_block
  ;;

  type token_queue =
    Token_queue of Pretty_core.token list *   (* stack of tokens *)
                   int                    *   (* block indent    *)
                   block_type                 (* block type      *)
  ;;

  let tq_empty ind typ = Token_queue ([], ind, typ)
  ;;

  let tq_enqueue (Token_queue (ts, ind, typ)) tok =
    Token_queue (tok::ts, ind, typ)
  ;;

  let tq_to_block (Token_queue (ts, ind, typ)) =
    match typ with
    | H_block -> Pretty_core.hblock (Cake.List.rev ts)
    | Hv_block -> Pretty_core.hvblock ind (Cake.List.rev ts)
    | V_block -> Pretty_core.vblock ind (Cake.List.rev ts)
    | C_block -> Pretty_core.block ind (Cake.List.rev ts)
  ;;

  type state =
    St of token_queue list ref (* intermediate result *)
  ;;

  let st_insert (St qs) tok =
    match !qs with
    | [] ->
        qs := [tq_enqueue (tq_empty 0 C_block) tok]
    | tq::tqs ->
        qs := tq_enqueue tq tok :: tqs
  ;;

  let st_remove (St qs) =
    match !qs with
    | [] -> failwith ("Pretty_imp.close_block: " ^
                      "Impossible: empty token_queue stack in state!")
    | tq::tqs ->
        qs := tqs;
        tq
  ;;

  let print_as st l str = st_insert st (Pretty_core.string str l)
  ;;

  let print_string st str = print_as st (Cake.String.size str) str
  ;;

  let print_break st l i = st_insert st (Pretty_core.break l i)
  ;;

  let print_space st = st_insert st Pretty_core.space
  ;;

  let new_block (St st) indent typ =
    st := tq_empty indent typ :: !st

  let open_block st indent = new_block st indent C_block
  ;;

  let open_hblock st = new_block st 0 H_block
  ;;

  let open_hvblock st indent = new_block st indent Hv_block
  ;;

  let open_vblock st indent = new_block st indent V_block
  ;;

  let close_block st =
    let tq = st_remove st in
    let tok = tq_to_block tq in
    st_insert st tok
  ;;


  let is_done (St st) =
    match !st with
    | [Token_queue ([tok], _, _)] -> true
    | _ -> false

  (* OA: Removed st_flush because its a no-op in this code.
     print_newline simply prints the newline character.
   *)

  let print_newline st =
    st_insert st Pretty_core.newline
  ;;

  let empty () : state =
    let st = St (ref [tq_empty 0 C_block]) in
    open_block st; st
  ;;

  let to_token (St st) =
    close_block (St st);
    match !st with
    | [Token_queue ([tok], _, _)] -> tok
    | [Token_queue ([], _, _)] -> failwith "Pretty_imp.exec: Empty token queue!"
    | _ :: _ -> failwith "Pretty_imp.exec: Unclosed blocks!"
    | _ -> failwith "Pretty_imp.exec: Impossible: empty token_stack queue!"
  ;;

end;; (* struct *)

module Pretty = struct

  (*include Pretty_imp;;*)

  let margin = ref 60;;

  (* Outputs what st holds, laid out within margin m, closing any open
     blocks, and empties it. *)
  let flush_to out m (Pretty_imp.St qs) =
    let st = Pretty_imp.St qs in
    let rec close_all () =
      match !qs with
      | _ :: _ :: _ -> Pretty_imp.close_block st; close_all ()
      | _ -> () in
    close_all ();
    match !qs with
    | [Pretty_imp.Token_queue ([], _, _)] -> ()
    | _ ->
        let tok = Pretty_imp.to_token st in
        qs := [Pretty_imp.tq_empty 0 Pretty_imp.C_block];
        App_list.iter out (Pretty_core.print m tok);;

end;; (* struct *)

(* OCaml's Format module, implemented with Pretty_imp and Pretty. *)

module Format = struct
  (* A formatter holds what has been printed to it but not yet flushed, the
     function that receives its text when flushed, and its right margin. *)
  type formatter = Formatter of Pretty_imp.state * (string -> unit) * int ref;;

  let pp_print_flush (Formatter (st, out, m)) () = Pretty.flush_to out !m st;;

  (* The formatter for stdout; its margin is Pretty.margin. *)
  let std_formatter = Formatter (Pretty_imp.empty (), Text_io.print, Pretty.margin);;
  (* The formatter for stderr, with OCaml's default margin of 78. *)
  let err_formatter = Formatter (Pretty_imp.empty (), Text_io.print_err, ref 78);;

  (* std_formatter and err_formatter write what they hold whenever no box is
     open, since Candle's REPL does not flush them after each phrase or at
     exit. Text inside a box waits for the box to close, so the box is laid out
     whole. Other formatters write only when flushed. *)
  let _settle (Formatter (Pretty_imp.St qs, _, _) as fmt) =
    if fmt == std_formatter || fmt == err_formatter then
      (match !qs with [_] -> pp_print_flush fmt () | _ -> ())
    else ();;

  let pp_print_as (Formatter (st, _, _) as fmt) l s =
    Pretty_imp.print_as st l s; _settle fmt;;
  let pp_print_string (Formatter (st, _, _) as fmt) s =
    Pretty_imp.print_string st s; _settle fmt;;
  let pp_print_break (Formatter (st, _, _) as fmt) l i =
    Pretty_imp.print_break st l i; _settle fmt;;
  let pp_print_space (Formatter (st, _, _) as fmt) () =
    Pretty_imp.print_space st; _settle fmt;;
  (* As OCaml's: ends the open boxes, writes what the formatter holds, and
     then a newline. *)
  let pp_print_newline (Formatter (_, out, _) as fmt) () =
    pp_print_flush fmt (); out "\n";;
  let pp_print_cut fmt () = pp_print_break fmt 0 0;;
  let pp_print_char fmt c = pp_print_string fmt (String.make 1 c);;
  let pp_print_int fmt n = pp_print_string fmt (string_of_int n);;
  (* string_of_float's text, as in OCaml; Candle's string_of_float prints
     differently from OCaml's (0.1 is 0.10000000000000000555). *)
  let pp_print_float fmt x = pp_print_string fmt (string_of_float x);;

  let pp_open_box (Formatter (st, _, _)) i = Pretty_imp.open_block st i;;
  let pp_open_hbox (Formatter (st, _, _)) () = Pretty_imp.open_hblock st;;
  let pp_open_vbox (Formatter (st, _, _)) i = Pretty_imp.open_vblock st i;;
  let pp_open_hvbox (Formatter (st, _, _)) i = Pretty_imp.open_hvblock st i;;
  let pp_close_box (Formatter (st, _, _) as fmt) () =
    Pretty_imp.close_block st; _settle fmt;;

  let pp_get_max_boxes (fmt:formatter) () = ~-1;;  (* TODO stub *)
  let pp_set_max_boxes (fmt:formatter) (i:int) = ();;  (* TODO stub *)
  let set_max_boxes (i:int) = ();;  (* TODO stub *)

  (* As OCaml 5.5.2 does: a margin below 1 is ignored and one above
     1000000009 is set to 1000000009. *)
  let pp_set_margin (Formatter (_, _, m)) n =
    if n < 1 then () else m := (if n > 1000000009 then 1000000009 else n);;
  let pp_get_margin (Formatter (_, _, m)) () = !m;;
  let set_margin n = pp_set_margin std_formatter n;;
  let get_margin () = pp_get_margin std_formatter ();;

  (* A formatter whose flushed text is added to b, with OCaml's default
     margin of 78. *)
  let formatter_of_buffer b =
    Formatter (Pretty_imp.empty (), Buffer.add_string b, ref 78);;

  (* Functions that print to std_formatter. *)
  let print_string s = pp_print_string std_formatter s;;
  let print_float x = pp_print_float std_formatter x;;
  let print_as l s = pp_print_as std_formatter l s;;
  let print_break l i = pp_print_break std_formatter l i;;
  let print_space () = pp_print_space std_formatter ();;
  let print_newline () = pp_print_newline std_formatter ();;
  let print_flush () = pp_print_flush std_formatter ();;

  let open_box i = pp_open_box std_formatter i;;
  let open_hbox () = pp_open_hbox std_formatter ();;
  let open_vbox i = pp_open_vbox std_formatter i;;
  let open_hvbox i = pp_open_hvbox std_formatter i;;
  let close_box () = pp_close_box std_formatter ();;

  (* As in Printf below; @ is a pretty-printing indication here, which formats
     do not support, so _printf_at is deliberately not a string. *)
  let _printf_std = std_formatter;;
  let _printf_err = err_formatter;;
  let _printf_put fmt s = pp_print_string fmt s;;
  let _printf_flush fmt = pp_print_flush fmt ();;
  let _printf_at = ();;
  let _printf_concat ss = Cake.String.concat ss;;
end;;

(* printf, eprintf, fprintf, bprintf and sprintf are keywords, which candle/boot
   lowers when they are applied to a literal format. The code it produces uses
   the names below from the module that the printf function is taken from, so
   Printf and Format must define the same ones, apart from those of bprintf,
   which only Printf has, as in OCaml. *)
module Printf = struct
  let _printf_std = Text_io.stdOut
  let _printf_err = Text_io.stdErr
  let _printf_put oc s = Text_io.output oc s
  (* Candle's channels are unbuffered. *)
  let _printf_flush oc = ()
  let _printf_bput b s = Buffer.add_string b s
  let _printf_bflush (b: Buffer.t) = ()
  let _printf_at = "@"
  let _printf_concat ss = Cake.String.concat ss
end;;

(* The conversions of a printf format, as candle/boot lowers it: each becomes a
   string, padded to its width if it has one. *)
module Candle = struct
  include Candle
  let printf_int n = string_of_int n
  (* A negative number is taken modulo 2^63, the range of OCaml's int. *)
  let printf_hex n =
    let rec go n s =
      let s = String.make 1 (String.get "0123456789abcdef" (n mod 16)) ^ s in
      if n < 16 then s else go (n / 16) s in
    go (if n < 0 then Cake.Int.(mod) n 9223372036854775808 else n) ""
  let printf_hex_alt n = if n = 0 then "0" else "0x" ^ printf_hex n
  let printf_bool b = if b then "true" else "false"
  let printf_float p x = format_fixed p x
  (* A width w: spaces before (lpad) or after (rpad, flag -) the conversion,
     or zeros after its sign (zpad, flag 0), up to w characters. *)
  let printf_fill w s c =
    let n = String.length s in if n >= w then "" else String.make (w - n) c
  let printf_lpad w s = printf_fill w s ' ' ^ s
  let printf_rpad w s = s ^ printf_fill w s ' '
  let printf_zpad w s =
    if String.length s > 0 && String.get s 0 = '-' then
      "-" ^ printf_fill w s '0' ^ String.sub s 1 (String.length s - 1)
    else printf_fill w s '0' ^ s
end;;
