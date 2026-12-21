needs "../../proof/tame_cases.ml";;
needs "../../proof/tame_pathjob.ml";;

let nc_test_paths table job =
  let before = length(x86_log()) in
  let check advice =
    let m,x,th = nc_forest_program advice 1024 job in
    MP (MP th table) (nc_vm_run m x []) in
  let wrong _ _ _ = nc_tg_pair (nc_lit 0) (nc_lit 0) in
  let m,x,_ = nc_forest_program wrong 1024 job in
  if can (nc_vm_run m x) [] || length(x86_log()) <> before then failwith "wrong path";
  let a = check nc_plain_path and b = check nc_guess_path in
  if not(aconv (concl a) (concl b)) || hyp a <> [] || hyp b <> [] ||
     length(x86_log()) <> before + 2 then failwith "path check";
  print_endline "NC_PATH_TEST_OK";;

let nc_path_replay workers =
  if x86_log() <> [] then failwith "prior observations";
  check_axioms();
  Fun.protect ~finally:(fun () -> set_x86_run false) (fun () ->
    set_x86_run true;
    let _,_,th = nc_table_program () in
    let table = MP th (nc_tame_observe "table" nc_table_program) in
    let def,enlarge,jobs,results = nc_tg_input 0 in
    nc_test_paths table (el 1 jobs);
    let build = nc_forest_program nc_guess_path 1024 in
    nc_tg_process_with build workers table results (nc_tg_pending jobs results);
    let r = nc_tg_rejoin 0 (lhand(concl def)) enlarge jobs (nc_tg_results results) in
    let target = rand(concl(SPECL [nc_ix 0;lhand(concl def)] NC_CLASSIFY)) in
    check_axioms();
    if hyp r <> [] || not(aconv (concl r) target) ||
       length(x86_log()) <> 3 + length jobs then failwith "path replay";
    Printf.printf "NC_PATH_REPLAY %d\n%!" (length(x86_log()));
    r);;
