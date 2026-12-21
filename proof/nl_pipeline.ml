(* Assemble ordinary V4 statements in the order of the input file, even
   if monitor calls finish out of order. Never import a proof from a log. *)
needs "../../proof/nl_native.ml";;
needs "../../proof/vm_parallel.ml";;

let rec nc_join_tree combine = function
  | [] -> failwith "nc_join_tree: no statements"
  | [x] -> x
  | xs ->
      let l,r = chop_list (length xs / 2) xs in
      combine (nc_join_tree combine l) (nc_join_tree combine r);;

let nc_join_using statement link compatible workers bound path expected =
  let before = length(x86_log()) and count = ref 0 and last = ref (-1) in
  if bound <= 0 then failwith "nc_join_nl: batch size";
  let groups = ref [] and current = ref [] and nt = ref 0 in
  let start = Unix.gettimeofday () in
  let produce submit =
    let flush () =
      if !current <> [] then (
        let group = rev !current and result = ref None in
        let first = fst(fst(hd group)) and i = length !groups in
        let target = end_itlist (fun a b -> mk_conj(a,b)) (map (snd o fst) group) in
        let (m,x,th,ts),prep = nc_timed (fun () -> link (map snd group)) in
        let finish obs elapsed =
          let proof = MP th obs in
          if hyp proof <> [] || not(aconv (concl proof) target)
          then failwith "nc_join_nl: group";
          result := Some proof;
          Printf.printf "NC_JOIN_GROUP %d %d %d %d %d %.6f %.6f\n%!"
            i first (length group) (length ts) m prep elapsed in
        submit m x ts finish;
        groups := (target,result):: !groups; current := []; nt := 0) in
    let record src id index tokens acc =
      let k = int_of_string id and n = length tokens in
      if k <= !last || n = 0 then failwith "nc_join_nl: order or token count";
      last := k;
      if !nt+n > 8192 || length !current >= bound then flush ();
      let goal = List.nth src.nl_cases index in
      let (call,th),elapsed = nc_timed (fun () -> statement src index) in
      if hyp th <> [] || not(aconv (rand(concl th)) goal)
      then failwith "nc_join_nl: source";
      Printf.printf "NC_JOIN_INPUT %d %d %d %.6f\n%!" k index n elapsed;
      (match !current with
       | (_, (prior,_,_))::_ when not(compatible prior call) -> flush ()
       | _ -> ());
      current := ((k,goal),(call,th,tokens)):: !current;
      incr count; nt := !nt + n; acc in
    ignore(nc_fold_jobs record path);
    flush () in
  check_axioms();
  let calls = Fun.protect ~finally:(fun () -> set_x86_run false) (fun () ->
    set_x86_run true; nc_native_pipeline workers produce) in
  let targets,slots = unzip (rev !groups) in
  let proved = map (fun r -> match !r with Some t -> t | None -> failwith "missing proof") slots in
  let result = nc_join_tree CONJ proved in
  let goal = nc_join_tree (fun a b -> mk_conj(a,b)) targets in
  check_axioms();
  if !count <> expected || length(x86_log()) <> before + calls ||
     calls <> length proved || hyp result <> [] || not(aconv (concl result) goal)
  then failwith "nc_join_nl: final target or count";
  Printf.printf "NC_JOIN_OK %d %d %.6f\n%!" !count calls (Unix.gettimeofday () -. start);
  result;;
