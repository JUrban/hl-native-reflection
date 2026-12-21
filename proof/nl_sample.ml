needs "../../proof/nl_prefix.ml";;
needs "../nl/nc_sample.ml";;

(* Export only the bytes of a numeral already in the resulting theorem. *)
let nc_export_program path count tm =
  let bytes = Bytes.make (8*count) '\000' in
  let rec emit i = function
  | Const("_0",_) -> ()
  | Comb(Const("BIT0",_),t) -> emit (i+1) t
  | Comb(Const("BIT1",_),t) ->
      let k = i / 8 in
      Bytes.set_uint8 bytes k (Bytes.get_uint8 bytes k lor (1 lsl (i mod 8)));
      emit (i+1) t
  | _ -> failwith "nc_export_program" in
  emit 0 (rand tm);
  let out = open_out_bin path in
  output_bytes out bytes; close_out out;;

let nc_sample_check () =
  let n,x,th = nc_instantiate (nc_jet_prefix ()) `tokens:cval` nc_sample in
  if hyp th <> [] then failwith "unresolved program";
  Printf.printf "NC_SAMPLE_WORDS %d\n%!" n;
  nc_export_program "../sample.vm" n x;
  th;;

let nc_sample_proof =
  let th = time nc_sample_check () in fun () -> th;;
