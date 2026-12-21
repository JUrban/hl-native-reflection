needs "../../proof/tame_job.ml";;
needs "../../proof/vm_native.ml";;

let nc_tg_prove table id job =
  let before = length (x86_runs()) and started = Unix.gettimeofday () in
  let m,x,th = nc_job_program job in
  let ready = Unix.gettimeofday () in
  let result = MP (MP th table) (nc_vm_run m x []) in
  let stopped = Unix.gettimeofday () in
  if hyp result <> [] || length (x86_runs()) <> before + 1
  then failwith "nc_tg_prove: audit";
  Printf.printf "NC_PART %d %d %.6f %.6f\n%!" id m
    (ready -. started) (stopped -. ready);
  result;;
