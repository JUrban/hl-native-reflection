needs "../../proof/nl_jet_compile.ml";;
needs "../../proof/vm_prefix.ml";;
let nc_jet_prefix =
  let prefix = time nc_prefix nc_jets in fun () -> prefix;;
