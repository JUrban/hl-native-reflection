(* Derived tools. INST on a small beta theorem substitutes all three
   numerals at once, without walking a million-bit operand repeatedly. *)
let nc_apply th a b =
  let rel = rand (concl th) in
  let av,bv,rv = `nc_a:num`,`nc_b:num`,`nc_r:num` in
  let eq = (RATOR_CONV (RATOR_CONV BETA_CONV THENC BETA_CONV) THENC BETA_CONV)
              (list_mk_comb(rel,[av;bv;rv])) in
  let obs = X86_RUN th a b in
  let r = rand (concl obs) in
  EQ_MP (INST [a,av; b,bv; r,rv] eq) obs;;
