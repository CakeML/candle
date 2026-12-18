(*
  This module attempts to provide a compatibility interface for the
  OCaml num library, which HOL Light uses.
 *)

module type NUM = sig

  val num_of_int : int -> num
  val int_of_num : num -> int
  val string_of_num : num -> string
  val float_of_num  : num -> float
  val num_of_string : string -> num

  val denominator : num -> num
  val numerator : num -> num

  val abs_num : num -> num
  val floor_num : num -> num
  val round_num : num -> num
  val ceiling_num : num -> num

  val ( +/ ) : num -> num -> num
  val ( -/ ) : num -> num -> num
  val ( */ ) : num -> num -> num
  val ( // ) : num -> num -> num

  val add_num : num -> num -> num
  val sub_num : num -> num -> num
  val mul_num : num -> num -> num
  val div_num : num -> num -> num
  val minus_num : num -> num

  (* These operations are for integers (unit denominator) *)

  val quo_num : num -> num -> num
  val mod_num : num -> num -> num

  val ( </ ): num -> num -> bool
  val ( >/ ) : num -> num -> bool
  val ( <=/ ) : num -> num -> bool
  val ( >=/ ) : num -> num -> bool
  val ( =/ ) : num -> num -> bool
  val ( <>/ ) : num -> num -> bool
  val le_num : num -> num -> bool
  val lt_num : num -> num -> bool
  val ge_num : num -> num -> bool
  val gt_num : num -> num -> bool
  val eq_num : num -> num -> bool

  val min_num : num -> num -> num
  val max_num : num -> num -> num
  val compare_num : num -> num -> int

  val ( **/) : num -> num -> num
  val power_num : num -> num -> num

  val is_integer_num : num -> bool;;

end;;

type num =
  | Int of int
  | Rat of Cake.Rat.rat
;;

let pp_num n =
  match n with
  | Int i -> pp_int i
  | Rat r -> pp_rat r
;;

module Candle = struct
  include Candle
  (* The normal form of a num: a rational with denominator 1 is an Int. *)
  let num_fix n =
    match n with
    | Int i -> n
    | Rat r ->
        if Cake.Rat.denominator r = 1 then
          Int (Cake.Rat.numerator r)
        else if Cake.Rat.denominator r = 0 then
          failwith "num_fix: division by zero"
        else n
end;;

module Num (* : NUM*) = struct

type num = num;;

let denominator n =
  match n with
  | Int i -> Int 1
  | Rat r -> Int (Cake.Rat.denominator r)
;;

let numerator n =
  match n with
  | Int i -> n
  | Rat r -> Int (Cake.Rat.numerator r)
;;

let abs_num n =
  match n with
  | Int i -> Int (abs i)
  | Rat r -> Rat (Cake.Rat.(/) (Cake.Rat.fromInt (abs (Cake.Rat.numerator r)))
                          (Cake.Rat.fromInt (Cake.Rat.denominator r)))
;;

let sign_num n =
  let sign i = if i < 0 then ~-1 else if i > 0 then 1 else 0 in
  match n with
  | Int i -> sign i
  | Rat r -> sign (Cake.Rat.numerator r)
;;

let num_of_int i = Int i
;;

let int_of_num n =
  match n with
  | Int i -> i
  | Rat r -> failwith "integer argument required"
;;

let string_of_num n =
  match n with
  | Int i -> string_of_int i
  | Rat r ->
      let n = Cake.Rat.numerator r in
      let d = Cake.Rat.denominator r in
      string_of_int n ^ "/" ^ string_of_int d
;;

let float_of_num n =
  match n with
  | Int i -> Cake.Double.fromInt i
  | Rat r ->
     (* TODO This is probably a terrible way of doing it in terms of
          precision *)
      let n = Cake.Double.fromInt (Cake.Rat.numerator r) in
      let d = Cake.Double.fromInt (Cake.Rat.denominator r) in
      Cake.Double.(/) n d
;;

let num_of_string s =
  match Cake.Int.fromString s with
  | None -> failwith "num_of_string"
  | Some i -> Int i
;;

let minus_num n =
  match n with
  | Int i -> Int (~-i)
  | Rat r -> Rat (rat_minus r)
;;

let (+/) x y =
  match x, y with
  | Int i, Int j -> Int (i + j)
  | Int i, Rat r -> Rat (Cake.Rat.(+) (Cake.Rat.fromInt i) r)
  | Rat r, Int i -> Rat (Cake.Rat.(+) r (Cake.Rat.fromInt i))
  | Rat i, Rat j -> Rat (Cake.Rat.(+) i j)
;;
let (+/) x y = Candle.num_fix (x +/ y);;
let add_num = (+/);;

let (-/) x y =
  match x, y with
  | Int i, Int j -> Int (i - j)
  | Int i, Rat r -> Rat (Cake.Rat.(-) (Cake.Rat.fromInt i) r)
  | Rat r, Int i -> Rat (Cake.Rat.(-) r (Cake.Rat.fromInt i))
  | Rat i, Rat j -> Rat (Cake.Rat.(-) i j)
;;
let (-/) x y = Candle.num_fix (x -/ y);;
let sub_num = (-/);;

let ( */) x y =
  match x, y with
  | Int i, Int j -> Int (i * j)
  | Int i, Rat r -> Rat (Cake.Rat.( * ) (Cake.Rat.fromInt i) r)
  | Rat r, Int i -> Rat (Cake.Rat.( * ) r (Cake.Rat.fromInt i))
  | Rat i, Rat j -> Rat (Cake.Rat.( * ) i j)
;;
let ( */) x y = Candle.num_fix (x */ y);;
let mul_num = ( */);;

(* A zero divisor fails as OCaml's Num does, with its messages. *)
let (//) x y =
  match x, y with
  | Int _, Int 0 -> failwith "create_ratio infinite or undefined rational number"
  | Rat _, Int 0 -> failwith "inverse_ratio infinite or undefined rational number"
  | Int i, Int j -> Rat (Cake.Rat.(/) (Cake.Rat.fromInt i) (Cake.Rat.fromInt j))
  | Int i, Rat r -> Rat (Cake.Rat.(/) (Cake.Rat.fromInt i) r)
  | Rat r, Int i -> Rat (Cake.Rat.(/) r (Cake.Rat.fromInt i))
  | Rat i, Rat j -> Rat (Cake.Rat.(/) i j)
;;
let (//) x y = Candle.num_fix (x // y);;
let div_num = (//);;

let quo_num x y =
  match x, y with
  | Int i, Int j ->
      let q = i / j in
      let r = i mod j in
      Int (if r >= 0 then q else if j > 0 then q - 1 else q + 1)
  | _ ->
      let q = x // y in
      match q with
      | Int _ -> q
      | Rat r -> Int (if sign_num y < 0 then Cake.Rat.ceiling r else Cake.Rat.floor r)
;;

let is_integer_num n =
  match n with
  | Int _ -> true
  | _ -> false;;

let mod_num x y =
  match x, y with
  | Int i, Int j ->
      let r = i mod j in
      Int (if r >= 0 then r else if j > 0 then r + j else r - j)
  | _ -> x -/ (y */ quo_num x y)
;;

let power_num b e =
  let rec pow b e =
    if e < 1 then
      Int 1
    else if e mod 2 <> 0 then b */ pow b (e - 1)
    else let p = pow b (e / 2) in
           p */ p in
  let n = match e with Int i -> i | Rat _ -> invalid_arg "power_num" in
  if n >= 0 then pow b n
  else if b = Int 0 then
    failwith "create_normalized_ratio infinite or undefined rational number"
  else (Int 1) // pow b (~- n)
;;

let ( **/) = power_num;;

let floor_num n =
  match n with
  | Int i -> n
  | Rat r -> Int (Cake.Int.div (Cake.Rat.numerator r) (Cake.Rat.denominator r))
;;

let round_num =
  let zero = Cake.Rat.fromInt 0 in
  let half = Cake.Rat.(/) (Cake.Rat.fromInt 1) (Cake.Rat.fromInt 2) in
  fun n ->
  match n with
  | Int _ -> n
  | Rat r ->
     let i =
       if Cake.Rat.(>=) r zero
       then Cake.Rat.floor   (Cake.Rat.(+) r half)
       else Cake.Rat.ceiling (Cake.Rat.(-) r half)
     in Int i
;;

let ceiling_num n =
  match n with
  | Int i -> n
  | Rat r -> Int (Cake.Rat.ceiling r)
;;

let compare_num x y =
  let rat_compare x y =
    if Cake.Rat.(<) x y then -1 else if Cake.Rat.(>) x y then 1 else 0 in
  match x, y with
  | Int i, Int j -> if i < j then -1 else if i > j then 1 else 0
  | Int i, Rat r -> rat_compare (Cake.Rat.fromInt i) r
  | Rat r, Int j -> rat_compare r (Cake.Rat.fromInt j)
  | Rat i, Rat j -> rat_compare i j
;;

let ( </) x y = compare_num x y < 0;;
let ( <=/) x y = compare_num x y <= 0;;
let ( >/) x y = compare_num x y > 0;;
let ( >=/) x y = compare_num x y >= 0;;
let ( =/) x y = compare_num x y = 0;;
let ( <>/) x y = compare_num x y <> 0;;

let lt_num = ( </);;
let le_num = ( <=/);;
let gt_num = ( >/);;
let ge_num = ( >=/);;
let eq_num = ( =/);;

let min_num x y = if x <=/ y then x else y;;
let max_num x y = if x >=/ y then x else y;;

let succ_num n = Int 1 +/ n;;

end;; (* struct *)
