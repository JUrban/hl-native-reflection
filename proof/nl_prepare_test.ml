(* The common term reifier caches proofs. Populate it before each pair.
   No observation is needed to compare the certificate implications. *)
needs "../../proof/nl_conclude.ml";;

let nc_prepare_cases price path =
  let f = Stdlib.open_in path in
  let rec loop current = match input_line f with
    | exception End_of_file -> ()
    | line ->
        match String.split_on_char '\t' line with
        | [id;name;i;_] ->
            let src = match current with
              | Some src when src.nl_source_id = name -> src
              | _ -> nl_prepare_source name in
            price src id (int_of_string i);
            loop (Some src)
        | _ -> failwith "nc_prepare_test: input" in
  Fun.protect ~finally:(fun () -> Stdlib.close_in f) (fun () -> loop None);;

let nc_prepare_test () =
  let count = ref 0 in
  let price src id index =
    let goal = List.nth src.nl_cases index in
    let expected,reference = nc_v4_statement src index in
    let run method_name f =
      let start = Sys.time() in
      let call,th = f src index in
      let t = Sys.time() -. start in
      if hyp th <> [] || not(aconv call expected) ||
         not(aconv (concl th) (concl reference)) ||
         not(aconv (rand(concl th)) goal) then failwith ("mismatch: "^id);
      Printf.printf "NC_PREPARE %s %s %.6f\n%!" id method_name t in
    let standard () = run "standard" nc_v4_statement
    and short () = run "direct" nc_short_statement in
    if !count mod 2 = 0 then (standard (); short ()) else (short (); standard ());
    incr count in
  check_axioms();
  nc_prepare_cases price "../prepare.tsv";
  check_axioms();
  if !count <> 58 then failwith "nc_prepare_test";
  print_endline "NC_PREPARE_OK";;
