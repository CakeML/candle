(*
  HOL Light's Num: the interface of the OCaml num library, with the
  behaviour of HOL Light's bignum_zarith.ml, the backend HOL Light builds
  with on OCaml 4.14 and 5, except where a definition says otherwise.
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
  val mult_num : num -> num -> num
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

(* A rational is truncated toward zero, as by Q.to_int in HOL Light's
   bignum_zarith.ml, the backend HOL Light builds with on OCaml 4.14 and 5.
   Candle's int is unbounded, so a value beyond 63 bits is returned where
   bignum_zarith.ml fails with "Z.Overflow". *)
let int_of_num n =
  match n with
  | Int i -> i
  | Rat r -> Cake.Rat.numerator r / Cake.Rat.denominator r
;;

let string_of_num n =
  match n with
  | Int i -> string_of_int i
  | Rat r ->
      let n = Cake.Rat.numerator r in
      let d = Cake.Rat.denominator r in
      string_of_int n ^ "/" ^ string_of_int d
;;

(* The double nearest to n, ties to even, as Q.to_float. A negative n that rounds
   to zero gives -0.; for some of these Q.to_float gives 0. Double.fromInt is
   exact on integers up to 2^53 in size, and reduces its argument modulo 2^64.
   So n/d, when n or d is larger, is first rounded to an integer q times a
   power of two, with q at most 2^53 and the power at least 2^-1074 (the least
   subnormal). *)
let float_of_num =
  let two53 = 9007199254740992 in
  let rec pow2 k =
    if k = 0 then 1
    else let h = pow2 (k / 2) in if k mod 2 = 0 then h * h else 2 * h * h in
  (* For n > 0, the k with 2^k <= n < 2^(k+1). With p = 2^k, strip n p k is
     (j, n / 2^j) for the j, a multiple of k, with n / 2^j < p. *)
  let rec strip n p k =
    if n < p then (0,n) else
    let (j,m) = strip n (p * p) (2 * k) in
    if m < p then (j,m) else (j + k,m / p) in
  let log2 n = fst (strip n 2 1) in
  (* n/d for n, d > 0 *)
  let ratio n d =
    let scale s = if s >= 0 then (n * pow2 s,d) else (n,d * pow2 (0 - s)) in
    let s = min (53 - (log2 n - log2 d)) 1074 in
    let (a,b) = scale s in
    let (s,(a,b)) = if a < two53 * b then (s,(a,b)) else (s - 1,scale (s - 1)) in
    let q = a / b and r = a mod b in
    let q = if 2 * r > b || (2 * r = b && q mod 2 = 1) then q + 1 else q in
    ldexp (Cake.Double.fromInt q) (0 - s) in
  let convert n d =
    if abs n <= two53 && d <= two53
    then Cake.Double.(/) (Cake.Double.fromInt n) (Cake.Double.fromInt d)
    else if n < 0 then ~-. (ratio (0 - n) d) else ratio n d in
  fun n ->
    match n with
    | Int i -> convert i 1
    | Rat r -> convert (Cake.Rat.numerator r) (Cake.Rat.denominator r)
;;

(* Reads an integer with CakeML's Int.fromString, which differs from
   bignum_zarith.ml's Z.of_string on signs ("~5"), base prefixes ("0x10"),
   underscores ("1_000") and "". *)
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
let mult_num = ( */);;

(* A zero divisor fails, with the messages of the num library (HOL Light's
   backend before OCaml 4.14); bignum_zarith.ml returns an infinite or
   undefined rational instead. *)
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

(* Euclidean division (the remainder is never negative) of the arguments
   truncated toward zero, as bignum_zarith.ml's quo_num and mod_num: the
   quotient and remainder of floored division by |j|, the quotient negated
   for a negative divisor. *)
let quo_num x y =
  let i = int_of_num x and j = int_of_num y in
  if j = 0 then raise Division_by_zero
  else Int (if j > 0 then Cake.Int.div i j else ~-(Cake.Int.div i (~-j)))
;;

let is_integer_num n =
  match n with
  | Int _ -> true
  | _ -> false;;

let mod_num x y =
  let i = int_of_num x and j = int_of_num y in
  if j = 0 then raise Division_by_zero
  else Int (Cake.Int.(mod) i (abs j))
;;

let power_num b e =
  let rec pow b e =
    if e < 1 then
      Int 1
    else if e mod 2 <> 0 then b */ pow b (e - 1)
    else let p = pow b (e / 2) in
           p */ p in
  let n = int_of_num e in
  if n >= 0 then pow b n
  (* Zero to a negative power fails, where bignum_zarith.ml returns an
     infinite rational. An exponent beyond 63 bits is used as it is, where
     bignum_zarith.ml fails with "Z.Overflow". *)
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

let succ_num n = Int (int_of_num n + 1);;

end;; (* struct *)
