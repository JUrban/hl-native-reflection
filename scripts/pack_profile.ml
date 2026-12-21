(* The timing script copies just the bit-packer from the checked source.
   Keep the slow expansion of the audit and all file I/O outside timers. *)
let nc_pack_profile prefix =
  let history = rev (x86_runs()) in
  do_list (fun (i,id) ->
    let _,x,y,_ = el i history in
    let file = "../"^prefix^"-"^id in
    let test part tm =
      let f = Stdlib.open_in_bin (file^part) in
      let raw = really_input_string f (in_channel_length f) in
      Stdlib.close_in f;
      for j=1 to 5 do
        let actual,s = nc_timed (fun () -> nc_pack (String.length raw) tm) in
        if actual <> raw then failwith "pack";
        Printf.printf "NC_PACK %d %s %d %.6f\n%!" i part j s
      done in
    test ".vm" x; test ".bin" y)
    [0,"10171";1,"13067";9,"16608"];;
