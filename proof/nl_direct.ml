(* The same V4 checker equations and wide reciprocal, compiled using
   existing operands directly. Keep separate from the reference timings. *)
needs "../../proof/vm_direct.ml";;
needs "../../proof/nl_wide.ml";;

let nc_direct_jets =
  let adapt th =
    if fst(strip_comb(lhand(concl th))) = `nl_binvpos` then
      [SPEC_ALL NC_DIVREM_STEP;REWRITE_RULE[NC_DIVREM_FST] th]
    else [th] in
  let eqs = flat (map adapt nc_jet_eqs) in
  let add th state =
    Printf.printf "NC_DIRECT %d %s\n%!" (fst state)
      (fst(dest_const(fst(strip_comb(lhand(concl th))))));
    nc_compile_direct state th in
  let code = time (rev_itlist add eqs) (1,[]) in
  Printf.printf "NC_DIRECT_WORDS %d\n%!" (fst code);
  fun () -> code;;

let nc_direct_template =
  let p = time nc_template (time nc_prefix (nc_direct_jets ())) in fun () -> p;;

let nc_direct_link src index =
  let call,statement = nc_v4_statement src index in
  let size,x,exec = nc_literal_instance (nc_direct_template ()) call in
  let result = DISCH (lhand(concl exec)) (MP statement (UNDISCH exec)) in
  if hyp result <> [] then failwith "nc_direct_link: unresolved premise";
  size,x,result;;
