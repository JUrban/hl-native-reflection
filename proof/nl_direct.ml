needs "../../proof/nl_build.ml";;

let nc_direct_jets = nc_build_v4 "NC_DIRECT" (fun th -> th);;

let nc_direct_template =
  let p = time nc_template (time nc_prefix (nc_direct_jets ())) in fun () -> p;;

let nc_direct_link src index =
  let call,statement = nc_v4_statement src index in
  let size,x,exec = nc_literal_instance (nc_direct_template ()) call in
  let result = DISCH (lhand(concl exec)) (MP statement (UNDISCH exec)) in
  if hyp result <> [] then failwith "nc_direct_link: unresolved premise";
  size,x,result;;
