(* The archive and packing statement in the pinned Flyspeck build. *)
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

let NC_IMPORT_CLASSIFICATION_EQ = prove
 (`import_tame_classification <=>
    (!g. g IN PlaneGraphs /\ tame g
         ==> ?y. MEM y nc_flyspeck_archive /\ iso_fgraph (fgraph g) y)`,
  PURE_REWRITE_TAC[The_kepler_conjecture.import_tame_classification;
                   The_kepler_conjecture.archive;NC_LP_ARCHIVE;IN_SET_OF_LIST] THEN
  PURE_REWRITE_TAC[IN] THEN REFL_TAC);;

let nc_import_classification th =
  nc_kepler_exact "graph" `import_tame_classification`
    (EQ_MP (SYM NC_IMPORT_CLASSIFICATION_EQ) th);;

let nc_kepler_bound =
    `!V:real^3->bool. packing V
       ==> ?c. !r. &1 <= r
                   ==> &(CARD(V INTER ball(vec 0,r))) <=
                       pi * r pow 3 / sqrt(&18) + c * r pow 2`;;
