(* The HOL session is single, with the OCaml 4 runtime lock. Spawn threads
   only for the existing X86_RUN call, which releases the lock while waiting
   for the monitor. Do all program construction and joining in the parent.
   Load threads.cma first. Do not fork this HOL process after starting it. *)
needs "../../proof/tame_chunk.ml";;
needs "../../proof/tame_rejoin.ml";;

let nc_tg_launch build table job =
  let m,x,th = build job in
  let program = nc_vm_program m 0 and y = nc_token_input [] in
  let linked = MP th table in
  let av,bv,rv = `nc_a:num`,`nc_b:num`,`nc_r:num` in
  let rel = rand (concl program) in
  let eq = (RATOR_CONV (RATOR_CONV BETA_CONV THENC BETA_CONV) THENC BETA_CONV)
              (list_mk_comb(rel,[av;bv;rv])) in
  let observe () = X86_RUN program x y in
  let finish obs =
    let r = rand(concl obs) in
    let fact = EQ_MP (INST [x,av;y,bv;r,rv] eq) obs in
    let proof = MP linked fact in
    if hyp proof <> [] then failwith "nc_tg_launch: open proof";
    proof in
  m,observe,finish;;

let nc_tg_process_with ?(retry=false) build workers table completed pending =
  if workers <= 0 then failwith "nc_tg_process: workers";
  let before = length (x86_log()) and finished = ref 0 in
  let mutex = Mutex.create () and event = Condition.create () in
  let queue = Queue.create () and active = ref 0 in
  let post f =
    Mutex.lock mutex;
    Queue.push f queue;
    Condition.signal event;
    Mutex.unlock mutex in
  let collect () =
    Mutex.lock mutex;
    while Queue.is_empty queue do Condition.wait event mutex done;
    let f = Queue.pop queue in
    Mutex.unlock mutex;
    decr active; f () in
  let launch (id,job) =
    if !active >= workers then collect ();
    let t = Unix.gettimeofday () in
    let m,observe,finish = nc_tg_launch build table job in
    let u = Unix.gettimeofday () in
    let run () =
      let obs = try Result.Ok(observe ()) with exn -> Result.Error exn in
      let v = Unix.gettimeofday () in
      post (fun () -> match obs with
        | Result.Error exn ->
            Printf.printf "%s %d %d %.6f %.6f %s\n%!"
              (if retry then "NC_PART_DEFER" else "NC_PART_FAILED")
              id m (u -. t) (v -. u) (Printexc.to_string exn)
        | Result.Ok th ->
            completed.(id) <- Some(finish th);
            incr finished;
            Printf.printf "NC_PART %d %d %.6f %.6f\n%!" id m (u -. t) (v -. u)) in
    ignore(Thread.create run ()); incr active in
  Fun.protect ~finally:(fun () -> while !active > 0 do collect () done)
              (fun () -> do_list launch pending);
  if length(x86_log()) <> before + !finished
  then failwith "nc_tg_process: inconsistent audit";
  check_axioms();
  Printf.printf "NC_PART_COUNT %d %d\n%!" !finished (length pending - !finished);;

let nc_tg_pending jobs completed =
  let rank (_, (p,b,size,_,_,_)) = if b then 0 else size in
  let todo = filter (fun (i,_) -> completed.(i) = None)
                    (List.mapi (fun i job -> i,job) jobs) in
  List.stable_sort (fun a b -> compare (rank b) (rank a)) todo;;

let nc_tg_results completed =
  Array.to_list (Array.map (function
    | None -> failwith "nc_tg_results: incomplete"
    | Some th -> th) completed);;

let nc_tg_process = nc_tg_process_with nc_job_program;;
