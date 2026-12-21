(* Derived tools. INST on a small beta theorem substitutes all three
   numerals at once, without walking a million-bit operand repeatedly. *)
needs "../../proof/arithmetic.ml";;

let nc_limbs =
  let rec count i = function
    | Const("_0",_) -> (i+63) / 64
    | Comb(Const(("BIT0" | "BIT1"),_),t) -> count (i+1) t
    | _ -> failwith "nc_limbs" in
  function Comb(Const("NUMERAL",_),t) -> count 0 t
         | _ -> failwith "nc_limbs";;

let nc_specialize code th m n p =
  let th = SPECL (map mk_small_numeral [m;n;p]) th in
  let fits = EQT_ELIM (NUM_REDUCE_CONV (lhand (concl th))) in
  REWRITE_RULE[code] (MP th fits);;

let nc_add_program m n = nc_specialize bignum_add_mc NC_ADD m n (max m n + 1)
and nc_mul_program m n = nc_specialize bignum_mul_mc NC_MUL m n (m+n);;

let nc_apply th a b =
  let rel = rand (concl th) in
  let av,bv,rv = `nc_a:num`,`nc_b:num`,`nc_r:num` in
  let eq = (RATOR_CONV (RATOR_CONV BETA_CONV THENC BETA_CONV) THENC BETA_CONV)
              (list_mk_comb(rel,[av;bv;rv])) in
  let obs = X86_RUN th a b in
  let r = rand (concl obs) in
  EQ_MP (INST [a,av; b,bv; r,rv] eq) obs;;

let nc_arith_conv op program tm =
  let a,b = dest_binop op tm in
  nc_apply (program (nc_limbs a) (nc_limbs b)) a b;;

let NATIVE_ADD_CONV = nc_arith_conv (rator (rator `1 + 2`)) nc_add_program
and NATIVE_MULT_CONV = nc_arith_conv (rator (rator `1 * 2`)) nc_mul_program;;
