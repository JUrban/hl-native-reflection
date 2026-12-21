(* Diagnostics only. Time the existing inference, without adding a timer
   or an output channel inside the kernel. Check the exact same targets. *)
needs "../../proof/nl_batch.ml";;
needs "../../proof/vm_export.ml";;

let nc_profile_input prefix template src id index tokens acc =
  let target = List.nth src.nl_cases index in
  let before = length (x86_log()) in
  let stage name f =
    let cpu = Unix.times () in
    let x,wall = nc_timed f in
    let after = Unix.times () in
    let self = after.Unix.tms_utime +. after.Unix.tms_stime -.
               cpu.Unix.tms_utime -. cpu.Unix.tms_stime
    and child = after.Unix.tms_cutime +. after.Unix.tms_cstime -.
                cpu.Unix.tms_cutime -. cpu.Unix.tms_cstime in
    Printf.printf "NC_PRICE %s %s %.6f %.6f %.6f\n%!" id name wall self child;
    x in
  let call,statement = stage "source" (fun () -> nc_v4_statement src index) in
  let m,x,th = stage "bytecode" (fun () ->
    let m,x,proof = nc_literal_instance (template ()) call in
    m,x,DISCH (lhand(concl proof)) (MP statement (UNDISCH proof))) in
  let program = stage "contract" (fun () -> nc_vm_program m (length tokens)) in
  let stream = stage "tokens" (fun () -> nc_token_input tokens) in
  let result = stage "apply" (fun () -> nc_apply program x stream) in
  let final = stage "join" (fun () -> MP th result) in
  if hyp final <> [] || not(aconv (concl final) target) ||
     length(x86_log()) <> before + 1 then failwith ("nc_profile_input: " ^ id);
  nc_export_program ("../"^prefix^"-"^id^".vm") m x;
  nc_export_program ("../"^prefix^"-"^id^".bin") (length tokens) stream;
  Printf.printf "NC_PRICED %s %d %d\n%!" id m (length tokens);
  final::acc;;

let nc_export_map prefix jets =
  let n,defs = jets () in
  let f = Stdlib.open_out ("../"^prefix^".map") in
  List.iter (fun (t,(i,_)) -> Printf.fprintf f "%d %s\n" i (fst(dest_const t))) (rev defs);
  Printf.fprintf f "%d literals\n" n;
  Stdlib.close_out f;;

let nc_profile_inputs prefix template =
  check_axioms();
  set_x86_run true;
  let results = Fun.protect ~finally:(fun () -> set_x86_run false)
      (fun () -> nc_fold_jobs (nc_profile_input prefix template) "../profile.tsv") in
  if length results <> 10 then failwith "nc_profile_inputs: coverage";
  check_axioms();
  print_endline "NC_PROFILE_OK";;
