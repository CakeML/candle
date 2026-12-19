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

end;;
