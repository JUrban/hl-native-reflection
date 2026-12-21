(* Timing helpers only, loaded after the proofs. Keep signals and resource
   limits local to a fresh child so the next row survives a timeout. *)
module Big = struct include Z end

let run label seconds f =
  flush_all ();
  match Unix.fork () with
  | 0 ->
      let cmd = Printf.sprintf "/usr/bin/prlimit --pid %d --as=12884901888"
                  (Unix.getpid ()) in
      if Sys.command cmd <> 0 then Unix._exit 3;
      Sys.set_signal Sys.sigalrm Sys.Signal_default;
      begin try
        let measure = f () in
        Gc.full_major ();
        Printf.printf "NC_BEGIN %s\n%!" label;
        ignore (Unix.alarm seconds);
        let start = Unix.gettimeofday () in
        let verify = measure () in
        let elapsed = Unix.gettimeofday () -. start in
        ignore (Unix.alarm 0);
        if not (verify ()) then Unix._exit 2;
        Printf.printf "NC_TIME %s %.9f\n%!" label elapsed;
        Unix._exit 0
      with exn ->
        Printf.printf "NC_ERROR %s %s\n%!" label (Printexc.to_string exn);
        Unix._exit 1
      end
  | pid ->
      match snd (Unix.waitpid [] pid) with
      | Unix.WEXITED 0 -> true
      | Unix.WSIGNALED n when n = Sys.sigalrm ->
          Printf.printf "NC_TIMEOUT %s %d\n%!" label seconds;
          false
      | _ -> failwith ("benchmark child failed: " ^ label)
