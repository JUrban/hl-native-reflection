needs "../../proof/nl_pipeline.ml";;
needs "../../proof/nl_series.ml";;
needs "../../proof/nl_bounds.ml";;

(* Cache one rule at a time. The ordinary reconstruction still handles
   sources of a different shape. Neither route can change the goal. *)
let nc_route_boxes () =
  let cached = ref None in
  let boxes = ref 0 and short = ref 0 and regular = ref 0 in
  let ordinary s i =
    try
      let r = nc_short_statement s i in incr short; r
    with Failure _ ->
      let r = nc_v4_statement s i in incr regular; r in
  let statement s i =
    let rule = match !cached with
      | Some(name,r) when name = s.nl_source_id -> r
      | _ ->
          let rule = if length s.nl_cases < 8 then None else
            try Some(nc_box_rule (nl_record s i)) with Failure _ -> None in
          cached := Some(s.nl_source_id,rule);
          rule in
    match rule with
    | None -> ordinary s i
    | Some f ->
        try let r = f (List.nth s.nl_cases i) in incr boxes; r
        with Failure _ -> ordinary s i in
  let report () =
    Printf.printf "NC_BOX_COUNTS %d %d %d\n%!" !boxes !short !regular in
  statement,report;;

let nc_join_series workers bound path expected =
  let statement,report = nc_route_boxes () in
  let result = nc_join_using statement nc_series_link (fun a b -> rand a = rand b)
                             workers bound path expected in
  report (); result;;
