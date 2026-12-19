open Kernel;;

let aty = mk_vartype "A";;
let bool_ty = mk_type ("bool", []);;

let vfree_in = call_vfree_in;;
let freesin = call_freesin;;
let frees = call_frees;;
let tyvars = call_tyvars;;
let type_vars_in_term = call_type_vars_in_term;;
let variant = call_variant;;
let type_of = call_type_of;;
(* As in fusion.ml, definitions () lists the theorems new_basic_definition
   has returned, most recent first. *)
let definitions, new_basic_definition =
  let the_definitions = ref ([]: thm list) in
  (fun () -> !the_definitions),
  (fun tm ->
     let dth = Kernel.new_basic_definition tm in
     the_definitions := dth :: !the_definitions; dth);;

let new_basic_type_definition tyname (absname,repname) th =
  Kernel.new_basic_type_definition (tyname, (absname, (repname, th)));;

let mk_fun_ty ty1 ty2 = mk_type("fun",[ty1; ty2]);;
let bty = mk_vartype "B";;

let is_eq tm =
  match tm with
    Comb(Comb(Const("=",_),_),_) -> true
  | _ -> false;;

let mk_eq =
  let eq = mk_const("=",[]) in
  fun (l,r) ->
    try let ty = type_of l in
        let eq_tm = inst [ty,aty] eq in
        mk_comb(mk_comb(eq_tm,l),r)
    with Failure _ -> failwith "mk_eq";;

(* -------------------------------------------------------------------------
 * Term and type comparison
 * ------------------------------------------------------------------------- *)

module Type = struct
  let rec equal ty1 ty2 =
    ty1 == ty2 ||
    (match ty1, ty2 with
     | Tyvar x1, Tyvar x2 -> x1 = x2
     | Tyapp (x1,a1), Tyapp (x2,a2) -> x1 = x2 && equal_list a1 a2
     | _ -> false)
  and equal_list tys1 tys2 =
    tys1 == tys2 ||
    (match tys1, tys2 with
     | [], [] -> true
     | ty1::r1, ty2::r2 -> equal ty1 ty2 && equal_list r1 r2
     | _ -> false)
  ;;
  let rec compare ty1 ty2 =
    if ty1 == ty2 then 0 else
    match ty1, ty2 with
    | Tyvar x1, Tyvar x2 -> String.compare x1 x2
    | Tyvar _, Tyapp _ -> -1
    | Tyapp _, Tyvar _ -> 1
    | Tyapp (x1,a1), Tyapp (x2,a2) ->
        let c = String.compare x1 x2 in
        if c <> 0 then c else compare_list a1 a2
  and compare_list tys1 tys2 =
    if tys1 == tys2 then 0 else
    match tys1, tys2 with
    | [], [] -> 0
    | [], _ -> -1
    | _, [] -> 1
    | ty1::r1, ty2::r2 ->
        let c = compare ty1 ty2 in
        if c <> 0 then c else compare_list r1 r2
  ;;
  let (<) ty1 ty2 = compare ty1 ty2 < 0
  ;;
  let (<=) ty1 ty2 = compare ty1 ty2 <> 1
  ;;
end;;

module Term = struct
  let rec equal t1 t2 =
    t1 == t2 ||
    (match t1, t2 with
     | Var (x1,ty1), Var (x2,ty2) -> x1 = x2 && Type.equal ty1 ty2
     | Const (x1,ty1), Const (x2,ty2) -> x1 = x2 && Type.equal ty1 ty2
     | Comb (s1,u1), Comb (s2,u2) -> equal s1 s2 && equal u1 u2
     | Abs (s1,u1), Abs (s2,u2) -> equal s1 s2 && equal u1 u2
     | _ -> false)
  ;;
  let rec compare t1 t2 =
    if t1 == t2 then 0 else
    match t1, t2 with
    | Var (x1,ty1), Var (x2,ty2) ->
        let c = String.compare x1 x2 in
        if c <> 0 then c else Type.compare ty1 ty2
    | Var _, _ -> -1
    | Const _, Var _ -> 1
    | Const (x1,ty1), Const (x2,ty2) ->
        let c = String.compare x1 x2 in
        if c <> 0 then c else Type.compare ty1 ty2
    | Const _, _ -> -1
    | Comb _, Var _ -> 1
    | Comb _, Const _ -> 1
    | Comb (s1,u1), Comb (s2,u2) ->
        let c = compare s1 s2 in
        if c <> 0 then c else compare u1 u2
    | Comb _, Abs _ -> -1
    | Abs (s1,u1), Abs (s2,u2) ->
        let c = compare s1 s2 in
        if c <> 0 then c else compare u1 u2
    | Abs _, _ -> 1
  ;;
  let (<) t1 t2 = compare t1 t2 < 0
  ;;
  let (>) t1 t2 = compare t1 t2 > 0
  ;;
  let (<=) t1 t2 = compare t1 t2 <> 1
  ;;
end;;

module Thm = struct
  let compare th1 th2 =
    Pair.compare (List.compare Term.compare) Term.compare
                 (dest_thm th1)
                 (dest_thm th2)
  ;;
  let (<) th1 th2 = compare th1 th2 < 0
  ;;
  let (<=) th1 th2 = compare th1 th2 <> 1
  ;;
end;;

let rec ordav env x1 x2 =
  match env with
  | [] -> Term.compare x1 x2
  | (t1,t2)::env ->
      if Term.equal x1 t1 then
        if Term.equal x2 t2 then
          0
        else
          -1
      else if Term.equal x2 t2 then
        1
      else
        ordav env x1 x2
;;

let rec orda env t1 t2 =
  if t1 == t2 && List.for_all (fun (x,y) -> Term.equal x y) env then 0 else
    match t1, t2 with
    | Var (_,_), Var (_,_) -> ordav env t1 t2
    | Const (_,_), Const (_,_) -> Term.compare t1 t2
    | Comb (s1, t1), Comb (s2, t2) ->
        let c = orda env s1 s2 in
        if c <> 0 then c else orda env t1 t2
    | Abs (s1, t1), Abs (s2, t2) ->
        let c = Type.compare (type_of s1) (type_of s2) in
        if c <> 0 then c else orda ((s1,s2)::env) t1 t2
    | Var (_,_), _ -> -1
    | _, Var (_,_) -> 1
    | Const (_,_), _ -> -1
    | _, Const (_,_) -> 1
    | Comb (_,_), _ -> -1
    | _, Comb (_,_) -> 1
;;

let alphaorder = orda []
;;


(* -------------------------------------------------------------------------
 * Fixes to the Kernel interface
 * ------------------------------------------------------------------------- *)

let aconv s t = alphaorder s t = 0;;

let tyvars t = List.map mk_vartype (tyvars t);;
let type_vars_in_term t = List.map mk_vartype (type_vars_in_term t);;

(* ------------------------------------------------------------------------- *)
(* Comparison function on theorems. Currently the same as equality, but      *)
(* it's useful to separate because in the proof-recording version it isn't.  *)
(* ------------------------------------------------------------------------- *)

let equals_thm th th' = dest_thm th = dest_thm th';;
