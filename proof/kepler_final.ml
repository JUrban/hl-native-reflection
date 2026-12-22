(* The final inference uses Flyspeck's theorem values, including the
   implication after the LP proof has discharged its premise. *)
needs "../../proof/kepler_archive.ml";;

let nc_kepler_exact name goal th =
  if hyp th <> [] || not (aconv (concl th) goal)
  then failwith ("unexpected Kepler theorem: " ^ name);
  th;;

let NC_LP_ARCHIVE =
  let graph_def = nc_flyspeck_archive() in
  nc_kepler_exact "archive"
    `tame_archive_lists = nc_flyspeck_archive`
    (nc_lp_archive_eq Good_list_archive.archive_const_def graph_def);;

let nc_import_classification =
  let equation = PURE_REWRITE_RULE
    [The_kepler_conjecture.archive;NC_LP_ARCHIVE;IN_SET_OF_LIST]
    The_kepler_conjecture.import_tame_classification in
  fun th ->
    let membership = PURE_REWRITE_RULE[IN] th in
    nc_kepler_exact "graph" `import_tame_classification`
      (EQ_MP (SYM equation) membership);;

let nc_prove_kepler graphs nonlinear =
  let main = nc_kepler_exact "implication"
    `import_tame_classification /\ the_nonlinear_inequalities
     ==> the_kepler_conjecture`
    The_kepler_conjecture.tame_nonlinear_imp_kepler_conjecture in
  let result = MP main (CONJ graphs nonlinear) in
  nc_kepler_exact "closed conclusion" `the_kepler_conjecture` result;;

let nc_kepler_statement th =
  let expanded = EQ_MP The_main_statement.the_kepler_conjecture_def th in
  nc_kepler_exact "packing bound"
    `!V:real^3->bool. packing V
       ==> ?c. !r. &1 <= r
                   ==> &(CARD(V INTER ball(vec 0,r))) <=
                       pi * r pow 3 / sqrt(&18) + c * r pow 2` expanded;;
