(* The LP archive and the certificates encode vertex i as the argument
   of NUM200 in Arith_num.mk_small_numeral_array i. Reuse typed CONS
   and NIL so there is no scan of the constant table for each face. *)
let nc_lp_graph_term =
  let list_of ty =
    let cons = mk_binop (mk_const("CONS",[ty,aty]))
    and nil = mk_const("NIL",[ty,aty]) in
    fun xs -> itlist cons xs nil in
  let face = list_of `:num` and graph = list_of `:num list` in
  let vertex i = rand (Arith_num.mk_small_numeral_array i) in
  fun g -> graph (map (fun f -> face (map vertex f)) g);;
