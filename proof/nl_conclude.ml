(* The V4 result already covers the full list of functions. Specialize
   it directly, without appending another copy. Use the saved equalities
   for the two outer conversions. The general reifier remains available. *)
needs "../../proof/nl_statement.ml";;

let nc_prop_imp left right =
  if aconv left right then DISCH left (ASSUME right) else
  let atoms = ref [] in
  let rec abstract t =
    if is_imp t || is_disj t || is_conj t || is_iff t then
      mk_comb(mk_comb(rator(rator t),abstract(lhand t)),abstract(rand t))
    else if is_neg t then mk_neg(abstract(rand t))
    else if t = `T` || t = `F` then t
    else
      try snd(find (fun (u,_) -> aconv t u) (!atoms))
      with Failure _ -> let v = genvar bool_ty in atoms := (t,v):: !atoms; v in
  let tm = mk_imp(left,right) in
  let form = abstract tm in
  try INST (!atoms) (TAUT form) with Failure _ -> TAUT tm;;

let nc_conclude =
  let components = end_itlist CONJ (Array.to_list (Array.get M_taylor.comp_thms_array 6)) in
  let membership = [IN_INTERVAL;Array.get M_taylor.dimindex_array 6;
                    M_taylor.gen_in_interval 6;components] in
  fun record cell pass pads ->
    let v = record.nl_variable_vector in
    let at_v = SPEC v (REWRITE_RULE[M_verifier.m_cell_list_pass;ITLIST] pass) in
    let disj = REWRITE_RULE[components] at_v in
    let standard = record.nl_standard in
    let lift = nc_prop_imp (rand(concl disj)) (lhand(concl standard)) in
    let point = MP standard (MP lift (UNDISCH disj)) in
    let dom = SPEC v (REWRITE_RULE[SUBSET] cell.nl_cell_subset) in
    let subset = PROVE_HYP (UNDISCH dom) point in
    let bounded = DISCH (lhand(concl dom)) subset in
    let closed = SPEC_ALL (GEN_ALL (REWRITE_RULE membership bounded)) in
    let th = if pads = [] then closed else
      REWRITE_RULE[REAL_LE_REFL] (INST (map (fun d -> `&0`,d) pads) closed) in
    let expanded = MP (nc_prop_imp (concl th) record.nl_converted) th in
    let back = EQ_MP (SYM record.nl_expansion) expanded in
    let result = SPEC_ALL(EQ_MP (SYM record.nl_reconstruction) back) in
    if hyp result <> hyp pass || not(aconv (concl result) record.nl_target)
    then failwith "nc_conclude: target or hypotheses";
    result;;

let nc_short_statement = nc_statement_using nc_conclude;;
