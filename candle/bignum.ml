(* ------------------------------------------------------------------------- *)
(* HOL Light's module Bignum, as bignum_zarith.ml defines it (the backend    *)
(* for OCaml 4.14 and 5), over candle/nums.ml's Num.                         *)
(* ------------------------------------------------------------------------- *)

module Bignum = struct

include Num

let num = Num.num_of_int

(* Upstream's NumExt; pa_j's lexer does not read NumExt as a module name. *)
module Numext = struct
  let numdom (r:num):num * num = (Num.numerator r, Num.denominator r)

  (* Of the arguments truncated toward zero, as bignum_zarith.ml's. *)
  let gcd_num (n1:num) (n2:num): num =
    Int (abs (Cake.Int.gcd (Num.int_of_num n1) (Num.int_of_num n2)))
end

include Numext

(* Truncated toward zero, as gcd_num's arguments. *)
let big_int_of_num (n:num) : int = Num.int_of_num n
let num_of_big_int (i:int) : num = Num.num_of_int i

end;;

(* HOL Light's Big_int. Candle's int is unbounded, so big_int is int, and
   these are the names HOL Light's files use. *)
module Big_int = struct
  type big_int = int
  let zero_big_int = 0
  let big_int_of_int (n:int) = n
  let sign_big_int n = if n < 0 then -1 else if n > 0 then 1 else 0
  let abs_big_int (n:int) = abs n
  let succ_big_int n = n + 1
  let pred_big_int n = n - 1
  let add_big_int m n = m + n
  let sub_big_int m n = m - n
  let mult_big_int m n = m * n
  let mult_int_big_int m n = m * n
  let eq_big_int (m:int) (n:int) = m = n
  let lt_big_int m n = m < n
  let le_big_int m n = m <= n
  (* The remainder is never negative, whatever the signs. *)
  let quomod_big_int m n =
    let q = m / n and r = m mod n in
    if r >= 0 then (q,r)
    else if n > 0 then (q - 1,r + n) else (q + 1,r - n)
  let div_big_int m n = fst (quomod_big_int m n)
  let mod_big_int m n = snd (quomod_big_int m n)
  let gcd_big_int m n = abs (Cake.Int.gcd m n)
  let power_int_positive_int m n =
    if n < 0 then invalid_arg "power_int_positive_int" else
    let rec pow b e =
      if e = 0 then 1
      else let h = pow (b * b) (e / 2) in if e mod 2 = 0 then h else b * h in
    pow m n
  (* The largest integer whose square is at most n: Newton's iteration down
     from a power of 2 above it. *)
  let sqrt_big_int n =
    if n < 0 then invalid_arg "Z.sqrt: square root of a negative number" else
    if n = 0 then 0 else
    let rec above x = if x * x > n then x else above (2 * x) in
    let rec down x = let y = (x + n / x) / 2 in if y >= x then x else down y in
    down (above 1)
end;;
