(* Compare the two programs on identical tokens and source goals. *)
needs "../../proof/nl_series.ml";;
needs "../../proof/nl_bounds.ml";;
needs "../../proof/nl_many.ml";;
needs "../../proof/nl_native.ml";;

let nc_test_series () =
  let before = length(x86_log()) in
  let header = ref None in
  let record src id i ts acc =
    let use = match !header with
      | Some f -> f
      | None ->
        let f = nc_box_rule (nl_record src i) in
        header := Some f; f in
    let x = List.nth src.nl_cases i in
    let call,statement = use x in
    let other,th = nc_v4_statement src i in
    if not(aconv call other && aconv (concl statement) (concl th))
    then failwith ("nc_test_series: source "^id);
    (call,statement,ts)::acc in
  let records = nc_fold_jobs record "../many-family.tsv" in
  if length records <> 8 then failwith "nc_test_series: count";
  let run link =
    let (m,x,th,ts),setup = nc_timed (fun () -> link records) in
    let proof,cost = nc_timed (fun () -> MP th (nc_vm_run m x ts)) in
    Printf.printf "NC_SERIES %d %.6f %.6f\n%!" m setup cost;
    proof in
  check_axioms();
  let th = Fun.protect ~finally:(fun () -> set_x86_run false) (fun () ->
    set_x86_run true;
    let control = run nc_many_link in
    let one = run nc_series_link in
    let next = run nc_series_link in
    if not(aconv (concl one) (concl control) && aconv (concl next) (concl one)) ||
       hyp control <> [] || hyp one <> [] || hyp next <> [] then failwith "nc_test_series: target";
    let m,x,_,ts = nc_series_link records in
    let refused = try ignore(nc_vm_run m x (rev(tl(rev ts))));false with
      Failure msg when msg = "X86_RUN: missing result" -> true in
    if not refused then failwith "nc_test_series: missing token";
    next) in
  check_axioms();
  if length(x86_log()) <> before + 3 then failwith "nc_test_series: audit";
  print_endline "NC_SERIES_OK"; th;;
