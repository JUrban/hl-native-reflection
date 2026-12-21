needs "../../proof/vm_template.ml";;
needs "../../proof/nl_link.ml";;

let nc_new_jet =
  let p = time nc_template (nc_jet_prefix ()) in fun () -> p;;

let nc_fast_link src index =
  let call,statement = nc_v4_statement src index in
  let size,x,exec = nc_literal_instance (nc_new_jet ()) call in
  let result = DISCH (lhand(concl exec)) (MP statement (UNDISCH exec)) in
  if hyp result <> [] then failwith "nc_fast_link: unresolved premise";
  size,x,result;;
