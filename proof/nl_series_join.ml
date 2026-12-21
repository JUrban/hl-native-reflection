needs "../../proof/nl_pipeline.ml";;
needs "../../proof/nl_series.ml";;
needs "../../proof/nl_bounds.ml";;

let nc_join_series workers bound path expected =
  let statement,report = nc_route_boxes () in
  let result = nc_join_using statement nc_series_link (fun a b -> rand a = rand b)
                             workers bound path expected in
  report (); result;;
