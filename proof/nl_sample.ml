needs "../../proof/nl_prefix.ml";;
needs "../nl/nc_sample.ml";;

needs "../../proof/vm_export.ml";;

let nc_sample_check () =
  let n,x,th = nc_instantiate (nc_jet_prefix ()) `tokens:cval` nc_sample in
  if hyp th <> [] then failwith "unresolved program";
  Printf.printf "NC_SAMPLE_WORDS %d\n%!" n;
  nc_export_program "../sample.vm" n x;
  th;;

let nc_sample_proof =
  let th = time nc_sample_check () in fun () -> th;;
