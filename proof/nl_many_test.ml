(* Compare eight calls with one, using the identical source implications.
   The final result is one HOL conjunction on both routes. *)
needs "../../proof/nl_many.ml";;
needs "../../proof/nl_native.ml";;

let nc_many_control (call,statement,tokens) =
  let m,x,th = nc_literal_instance (nc_direct_template ()) call in
  m,x,DISCH (lhand(concl th)) (MP statement (UNDISCH th)),tokens;;

let nc_many_group name =
  let input src id index tokens acc =
    let goal = List.nth src.nl_cases index in
    let (call,th),elapsed = nc_timed (fun () -> nc_v4_statement src index) in
    if not(aconv (rand(concl th)) goal) || hyp th <> [] then failwith "source";
    Printf.printf "NC_MANY_INPUT %s %s %d %.6f\n%!" name id (length tokens) elapsed;
    (goal,(call,th,tokens))::acc in
  let goals,records = unzip (nc_fold_jobs input ("../many-"^name^".tsv")) in
  let goal = end_itlist (fun a b -> mk_conj(a,b)) goals in
  let run i bundled =
    let before = length(x86_log()) in
    let programs,prepare = nc_timed (fun () ->
      if bundled then [nc_many_link records] else map nc_many_control records) in
    let invoke (m,x,th,ts) = MP th (nc_vm_run m x ts) in
    let result,elapsed = nc_timed (fun () -> end_itlist CONJ (map invoke programs)) in
    if not(aconv (concl result) goal) || hyp result <> [] ||
       length(x86_log()) <> before + length programs then failwith "many: target or audit";
    let size = itlist (fun (m,_,_,_) n -> m+n) programs 0 in
    Printf.printf "NC_MANY %s %d %d %d %.6f %.6f\n%!" name i (length programs)
      size prepare elapsed;
    result in
  if length records <> 8 then failwith "many: group size";
  let trials = map (fun i ->
    let first = run i (i mod 2 = 1) in
    let second = run i (i mod 2 = 0) in
    if not(aconv (concl first) (concl second)) then failwith "many: different goals";
    second) [0;1;2;3] in
  let m,x,_,ts = nc_many_link records in
  let before = length(x86_log()) in
  let accepted = try ignore(nc_vm_run m x (rev(tl(rev ts)))); true with
    Failure msg when msg = "X86_RUN: missing result" -> false in
  if accepted || length(x86_log()) <> before then failwith "many: incomplete final record";
  Printf.printf "NC_MANY_REFUSED %s\n%!" name;
  hd trials;;

let nc_many_test () =
  check_axioms();
  let before = length(x86_log()) in
  let th = Fun.protect ~finally:(fun () -> set_x86_run false) (fun () ->
    set_x86_run true;
    let a = nc_many_group "single" in
    let b = nc_many_group "family" in CONJ a b) in
  if hyp th <> [] || length(x86_log()) <> before + 72 then failwith "many: audit";
  check_axioms();
  print_endline "NC_MANY_OK";
  th;;
