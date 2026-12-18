(* ------------------------------------------------------------------------- *)
(* The module Bignum of bignum_num.ml, over candle/nums.ml's Num.            *)
(* ------------------------------------------------------------------------- *)

module Bignum = struct

include Num

let num = Num.num_of_int

(* Upstream's NumExt; pa_j's lexer does not read NumExt as a module name. *)
module Numext = struct
  let numdom (r:num):num * num = (Num.numerator r, Num.denominator r)

  let gcd_num (n1:num) (n2:num): num =
    match n1, n2 with
    | Int i, Int j -> Int (abs (Cake.Int.gcd i j))
    | _ -> failwith "big_int_of_ratio"
end

include Numext

end;;
