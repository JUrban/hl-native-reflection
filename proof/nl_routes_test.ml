(* In stock HOL, compare the selected reconstruction with the ordinary
   derivation for representatives of every ordinary source family. *)
needs "../../proof/nl_prepare_test.ml";;
needs "../../proof/nl_bounds.ml";;

let nc_routes_test () =
  let statement,counts = nc_route_boxes () in
  let n = ref 0 in
  let compare_case src id i =
    let call,th = statement src i in
    let direct,refth = nc_v4_statement src i in
    if hyp th <> [] || hyp refth <> [] || not(aconv call direct) ||
       not(aconv (concl th) (concl refth)) ||
       not(aconv (rand(concl th)) (List.nth src.nl_cases i))
    then failwith ("nc_routes_test: mismatch "^id);
    incr n;
    Printf.printf "NC_ROUTE_OK %s %d\n%!" id i in
  check_axioms();
  nc_prepare_cases compare_case "../routes.tsv";
  counts ();
  check_axioms();
  if !n <> 1075 then failwith "nc_routes_test: count";
  print_endline "NC_ROUTES_OK";;
