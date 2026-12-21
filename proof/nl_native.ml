needs "../../proof/vm_native.ml";;
needs "../../proof/nl_link.ml";;

let nc_timed f =
  let t = Unix.gettimeofday () in
  let r = f () in r,Unix.gettimeofday () -. t;;

let nc_prove_case link src id index tokens =
  let before = length (x86_runs()) in
  let target = List.nth src.nl_cases index in
  let (m,x,th),prepare = nc_timed (fun () -> link src index) in
  let result,run = nc_timed (fun () -> MP th (nc_vm_run m x tokens)) in
  if hyp result <> [] || not(aconv (concl result) target) ||
     length (x86_runs()) <> before + 1
  then failwith ("nc_prove_case: " ^ id);
  Printf.printf "NC_PROVED %s %d %d %d %.6f %.6f %s\n%!" id index m (length tokens)
    prepare run (Digest.to_hex(Digest.string(string_of_thm result)));
  result;;

let nc_fold_jobs prove path =
  let ch = Stdlib.open_in path in
  let rec loop current results =
    match input_line ch with
    | exception End_of_file -> rev results
    | line ->
      match String.split_on_char '\t' line with
      | [id;name;i;data] ->
        let src = match current with
          | Some src when src.nl_source_id = name -> src
          | _ ->
             let src,elapsed = nc_timed (fun () -> nl_prepare_source name) in
             Printf.printf "NC_CASES %s %d %.6f\n%!" id (length src.nl_cases) elapsed;
             src in
        let tokens = List.map int_of_string (String.split_on_char ' ' data) in
        let results = prove src id (int_of_string i) tokens results in
        loop (Some src) results
      | _ -> failwith "nc_run_jobs: malformed input" in
  Fun.protect ~finally:(fun () -> Stdlib.close_in ch) (fun () -> loop None []);;

let nc_run_jobs link = nc_fold_jobs
  (fun src id index tokens acc -> nc_prove_case link src id index tokens :: acc);;

let nc_test_refusals link =
  let before = length (x86_runs()) in
  let m,x,_ = link (nl_prepare_source "prep-8631418063") 0 in
  do_list (fun tokens ->
    let rejected = try ignore(nc_vm_run m x tokens); false with
      Failure msg when msg = "X86_RUN: missing result" -> true in
    if not rejected || length (x86_runs()) <> before
    then failwith "nc_test_refusals") [[];[0;0];[1];[-1]];
  print_endline "NC_REFUSED 4";;

let nc_examples link =
  check_axioms();
  if x86_runs() <> [] then failwith "nc_examples: prior observation";
  Fun.protect ~finally:(fun () -> set_x86_run false) (fun () ->
    set_x86_run true;
    nc_test_refusals link;
    let results = nc_run_jobs link "../examples.tsv" in
    check_axioms();
    if length results <> 9 || length (x86_runs()) <> 9
    then failwith "nc_examples: count";
    print_endline "NC_FAMILY_READY";
    results);;
