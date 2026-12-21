(* The 60 exceptional records have three distinct proof routes. *)
needs "../../proof/nl_gradient.ml";;
needs "../nl/nc_legacy.ml";;

let nc_read_tokens path =
  let ch = Stdlib.open_in path in
  let rec read acc =
    match input_line ch with
    | exception End_of_file -> rev acc
    | line ->
        let ws = filter (fun s -> s <> "") (String.split_on_char ' ' (String.trim line)) in
        read (List.rev_append (map int_of_string ws) acc) in
  Fun.protect ~finally:(fun () -> Stdlib.close_in ch) (fun () -> read []);;

let nc_aux_prove id name route paths =
  let streams = map nc_read_tokens paths in
  let src = nl_prepare_source name in
  if length src.nl_cases <> 1 then failwith ("nc_aux_prove: source " ^ name);
  let before = length (x86_runs()) in
  let prove () =
    match route with
    | "legacy" ->
        let record = nl_record src 0 in
        (if id = "8832" || id = "7534" then nl_legacy_thm2 else nl_legacy_thm) record,0
    | "v4arc" ->
        nl_arc_dump src id 0;
        nc_arc id streams,length streams
    | "v4sharp" -> nc_sharp src id streams,1 + length streams
    | _ -> failwith ("nc_aux_prove: route " ^ route) in
  let (result,count),elapsed = nc_timed prove in
  if hyp result <> [] || not(aconv (concl result) (hd src.nl_cases)) ||
     length(x86_runs()) <> before + count then failwith ("nc_aux_prove: " ^ id);
  Printf.printf "\nNC_AUX %s %s %d %.6f %s\n%!" id route count elapsed
    (Digest.to_hex(Digest.string(string_of_thm result)));
  result;;

let nc_aux_run path =
  let f = Stdlib.open_in path in
  let rec loop acc =
    match input_line f with
    | exception End_of_file -> rev acc
    | line ->
       match String.split_on_char '\t' line with
       | id::name::route::paths -> loop (nc_aux_prove id name route paths :: acc)
       | _ -> failwith "nc_aux_run: malformed job" in
  Fun.protect ~finally:(fun () -> Stdlib.close_in f) (fun () ->
    let results = loop [] in
    check_axioms();
    Printf.printf "NC_EXTRA %d\n%!" (length results);
    results);;
