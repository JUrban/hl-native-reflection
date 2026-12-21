needs "../../proof/nl_batchproof.ml";;
needs "../../proof/nl_direct.ml";;

let nc_many_template =
  let eqs = map SPEC_ALL [NC_TAKE_CODE;NC_DROP_CODE;NC_MANY_CODE;nc_many_fn] in
  let code = rev_itlist (fun eq state -> nc_compile_direct state eq)
                eqs (nc_direct_jets ()) in
  let p = time nc_template (time nc_prefix code) in fun () -> p;;

let nc_many_link_with instantiate records =
  let link jobs =
    let call = list_mk_comb (`nc_many_fn`,[`tokens:cval`;jobs;nc_lit 0]) in
    instantiate (nc_many_template ()) call in
  nc_split_link NC_MANY_SPLIT nl_cv_pair link records;;

let nc_many_link records = nc_many_link_with nc_literal_instance records;;
