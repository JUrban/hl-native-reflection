(* The graph job archive uses HOL numerals. Flyspeck's good_list_archive
   builds its list with the outer NUM200 symbol stripped. Prove an
   equality between the actual lists by congruence, in the original order. *)
let nc_lp_archive_eq lp_def native_def =
  let cache = Hashtbl.create 32 in
  let digit tm =
    try Hashtbl.find cache tm with Not_found ->
    let wrapped = mk_comb(Arith_num.num_const,tm) in
    let drop = REWR_CONV Arith_num.NUM_THM wrapped in
    let eq = TRANS (SYM drop) (Arith_num.NUM_TO_NUMERAL_CONV wrapped) in
    Hashtbl.add cache tm eq; eq in
  let lift ty cv =
    let cons = REFL (mk_const("CONS",[ty,aty]))
    and nil = REFL (mk_const("NIL",[ty,aty])) in
    let rec go tm =
      if is_const tm then nil else
      let x,xs = dest_cons tm in
      MK_COMB (MK_COMB (cons,cv x),go xs) in go in
  let face = lift `:num` digit in
  let graph = lift `:num list` face in
  let archive = lift `:(num list)list` graph in
  let step = archive (rand(concl lp_def)) in
  let result = TRANS (TRANS lp_def step) (SYM native_def) in
  if hyp result <> [] then failwith "archive hypotheses";
  result;;
