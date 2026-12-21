needs "../../proof/nl_build.ml";;
needs "../../proof/vm_share.ml";;

let nc_fields_jets = nc_build_v4 "NC_FIELDS" nc_share_fields;;

let nc_fields_template =
  let p = time nc_template (time nc_prefix (nc_fields_jets ())) in fun () -> p;;
