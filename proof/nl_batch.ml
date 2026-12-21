(* Each child reuses the already proved library and exits after a bounded
   batch. Its theorems stay in its own HOL session. No theorem serialization
   or re-import occurs. *)
needs "../../proof/nl_native.ml";;
needs "../../proof/nl_fast.ml";;

let nc_child path =
  let out = Stdlib.open_out_gen [Open_wronly; Open_creat; Open_excl] 0o600
                                (path ^ ".log") in
  let fd = Unix.descr_of_out_channel out in
  Unix.dup2 fd Unix.stdout;
  Unix.dup2 fd Unix.stderr;
  Stdlib.close_out out;
  let before = length (x86_runs()) in
  let errors = ref 0 in
  let prove src id index tokens acc =
    try nc_prove_case nc_fast_link src id index tokens :: acc with exn ->
      incr errors;
      Printf.printf "NC_FAILED %s %s\n%!" id (Printexc.to_string exn);
      acc in
  set_x86_run true;
  let results = nc_fold_jobs prove path in
  set_x86_run false;
  check_axioms();
  if length (x86_runs()) <> before + length results
  then failwith "nc_child: inconsistent audit";
  Printf.printf "NC_CHECKED %d %d\n%!" (length results) !errors;
  if !errors = 0 then 0 else 1;;

let nc_parallel workers folder =
  if workers <= 0 then failwith "nc_parallel: workers";
  let f = Stdlib.open_in (folder ^ "/jobs.list") in
  let rec read acc = match input_line f with
    | exception End_of_file -> Stdlib.close_in f; rev acc
    | job -> read ((folder ^ "/" ^ job)::acc) in
  let todo = read [] in
  let running = ref [] and errors = ref 0 in
  let wait () =
    let pid,status = Unix.wait () in
    let path = assoc pid !running in
    running := List.remove_assoc pid !running;
    if not(nc_process_ok status) then
      (incr errors; Printf.printf "NC_INCOMPLETE %s\n%!" path) in
  let spawn path =
    if length !running >= workers then wait ();
    flush_all ();
    match Unix.fork () with
    | 0 ->
        let code = try nc_child path with exn ->
          Printf.eprintf "NC_ABORT %s %s\n%!" path (Printexc.to_string exn); 2 in
        flush_all (); Stdlib.exit code
    | pid -> running := (pid,path)::!running in
  check_axioms();
  do_list spawn todo;
  while !running <> [] do wait () done;
  Printf.printf "NC_BATCHES %d %d\n%!" (length todo) !errors;
  if !errors <> 0 then failwith "nc_parallel: incomplete batches";;
