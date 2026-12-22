(* The same verifier and the same final ALL proof as Flyspeck. Keep
   successful files in this HOL process so a later failure can be debugged
   without repeating them. No proof serialization or worker imports. *)

let nc_lp_order =
  let hard i = if i = 7 then "hard_7.tar.gz" else Printf.sprintf "hard_%d.dat" i in
  let easy i = Printf.sprintf "easy_%d.dat" i in
  map hard [2;10] @ [easy 1] @
  map hard [8;4;3;14;12;13;6;11;9;15;1;5;7] @ map easy (2--24);;

let nc_lp_file,nc_lp_verify =
  let results = Hashtbl.create 40 in
  let total_leaves = ref 0 in
  nc_lp_cache 20;
  Flyspeck_lp.nc_balanced := true;
  let check file =
    if not (List.mem file nc_lp_order) then failwith "unknown LP file";
    if Good_list_archive.test_archive_ids <> [] ||
       length Good_list_archive.archive_const_ids <> 19715
    then failwith "partial archive";
    try Hashtbl.find results file with Not_found ->
    let dir = !Verify_all.cert_dir in
    let path = Filename.concat dir file in
    Verify_all.init_ineqs();
    let open Flyspeck_lp in
    nc_leaves := 0; nc_step_s := 0.; nc_row_s := 0.; nc_sum_s := 0.;
    let h0,m0 = nc_lp_stats() in
    let start = Unix.gettimeofday() in
    let out,wall = Verify_all.verify_file []
      (Some Good_list_archive.good_list_archive_table) path
      (length nc_lp_order - Hashtbl.length results) in
    let stop = Unix.gettimeofday() in
    check_axioms();
    let h1,m1 = nc_lp_stats() in
    Printf.printf "NC_LP_REUSE %s %d %d\n%!" file (h1-h0) (m1-m0);
    Printf.printf "NC_LP_SUM %s %.6f\n%!" file !nc_sum_s;
    Printf.printf "NC_LP_FILE %s %d %d %.6f %.6f %.6f %.6f\n%!"
      file (length out) !nc_leaves !nc_row_s (!nc_step_s -. !nc_row_s)
      wall (stop -. start);
    Hashtbl.add results file (out,wall);
    total_leaves := !total_leaves + !nc_leaves;
    out,wall in
  let verify () =
    let results = List.map check nc_lp_order in
    nc_lp_cache 0;
    Flyspeck_lp.nc_balanced := false;
    let ids = List.map fst (List.flatten (List.map fst results)) in
    if length ids <> 19715 ||
       List.sort compare ids <> List.sort compare Good_list_archive.archive_const_ids ||
       length (setify ids) <> length ids
    then failwith "LP certificate identifiers";
    if !total_leaves <> 43078 then failwith "LP leaf count";
    Printf.printf "NC_LP_TOTAL %d %d %d\n%!"
      (length results) (length ids) !total_leaves;
    results in
  (fun name -> ignore(check name)),verify;;
