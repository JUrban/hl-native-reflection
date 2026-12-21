(* The caller builds and joins ordinary theorems. Only X86_RUN takes
   place in another OCaml thread, with the same kernel and audit. Load
   threads.cma first. A failed observation never invokes its continuation. *)
needs "../../proof/vm_native.ml";;

let nc_native_pipeline workers produce =
  if workers <= 0 then failwith "nc_native_pipeline: workers";
  let before = length (x86_log()) in
  let mutex = Mutex.create () and event = Condition.create () in
  let queue = Queue.create () and active = ref 0 and sent = ref 0 in
  let post f =
    Mutex.lock mutex; Queue.push f queue; Condition.signal event; Mutex.unlock mutex in
  let collect () =
    Mutex.lock mutex;
    while Queue.is_empty queue do Condition.wait event mutex done;
    let f = Queue.pop queue in
    Mutex.unlock mutex;
    decr active; f () in
  let submit m x tokens finish =
    if !active >= workers then collect ();
    let program = nc_vm_program m (length tokens) and y = nc_token_input tokens in
    let av,bv,rv = `nc_a:num`,`nc_b:num`,`nc_r:num` in
    let eq = (RATOR_CONV (RATOR_CONV BETA_CONV THENC BETA_CONV) THENC BETA_CONV)
               (list_mk_comb(rand(concl program),[av;bv;rv])) in
    let observe () =
      let start = Unix.gettimeofday () in
      let outcome = try Result.Ok(X86_RUN program x y) with exn -> Result.Error exn in
      let elapsed = Unix.gettimeofday () -. start in
      post (fun () -> match outcome with
        | Result.Error exn -> raise exn
        | Result.Ok obs ->
            let r = rand(concl obs) in
            finish (EQ_MP (INST [x,av;y,bv;r,rv] eq) obs) elapsed) in
    ignore(Thread.create observe ()); incr active; incr sent in
  let drain () =
    let error = ref None in
    while !active > 0 do
      try collect () with exn -> if !error = None then error := Some exn
    done;
    match !error with Some exn -> raise exn | None -> () in
  Fun.protect ~finally:drain (fun () -> produce submit);
  if length(x86_log()) <> before + !sent then failwith "nc_native_pipeline: audit";
  !sent;;
