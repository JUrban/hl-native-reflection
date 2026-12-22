(* Price caching and the order of addition over the complete terminal proofs of the same LP file.
   Use only the small hard_2 and hard_10 files here. They are checked
   again by the main verifier. Nothing obtained here is a proof input. *)
let nc_lp_trial bits name =
  if not (List.mem name ["hard_2.dat";"hard_10.dat"])
  then failwith "LP trial file";
  Verify_all.init_ineqs();
  let cases = Lp_certificate.read_lp_certificates
    (Filename.concat !Verify_all.cert_dir name) in
  let open Flyspeck_lp in
  let check_term c =
    let open List_hypermap_computations in
    let id,g = convert_to_list c.Lp_certificate.hypermap_string in
    let good = Hashtbl.find Good_list_archive.good_list_archive_table id in
    let direct = nc_lp_graph_term g in
    if direct <> to_num (create_hol_list g) || direct <> rand (concl good)
    then failwith "LP certificate graph" in
  do_list check_term cases;
  let check c =
    let id = fst (List_hypermap_computations.convert_to_list
                    c.Lp_certificate.hypermap_string) in
    let good = Hashtbl.find Good_list_archive.good_list_archive_table id in
    verify_lp_certificate c (Some good) in
  let run (b,pairwise) =
    nc_balanced := pairwise; nc_sum_s := 0.;
    nc_lp_cache b;
    nc_leaves := 0; nc_step_s := 0.; nc_row_s := 0.;
    let start = Unix.gettimeofday() in
    let answers = List.map check cases in
    let elapsed = Unix.gettimeofday() -. start in
    let hits,misses = nc_lp_stats() in
    Printf.printf "NC_LP_TRIAL %s %d %b %d %d %d %.6f %.6f %.6f %.6f\n%!"
      name b pairwise !nc_leaves hits misses !nc_row_s !nc_sum_s (!nc_step_s -. !nc_row_s) elapsed;
    answers in
  let same a b = aconv (concl a) (concl b) && List.for_all2 aconv (hyp a) (hyp b) in
  Fun.protect ~finally:(fun () -> nc_balanced := false; nc_lp_cache 0) (fun () ->
    let original = run (0,false) in
    do_list (fun b ->
      if not (List.for_all2 same original (run b)) then failwith "different LP result")
      [(bits,false);(bits,true);(bits,true);(bits,false);(0,false)];
    check_axioms();
    Printf.printf "NC_LP_TRIAL_OK %s\n%!" name);;
