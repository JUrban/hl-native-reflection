needs "../../proof/nl_pipeline.ml";;
needs "../../proof/nl_many.ml";;

let nc_join_nl workers =
  nc_join_using nc_v4_statement nc_many_link (fun _ _ -> true) workers;;
