(* The same V4 checker equations and wide reciprocal, compiled using
   existing operands directly. Keep separate from the reference timings. *)
needs "../../proof/vm_direct.ml";;
needs "../../proof/nl_wide.ml";;

let nc_build_v4 label transform =
  let adapt th =
    if fst(strip_comb(lhand(concl th))) = `nl_binvpos` then
      [SPEC_ALL NC_DIVREM_STEP;REWRITE_RULE[NC_DIVREM_FST] th]
    else [th] in
  let eqs = flat (map adapt nc_jet_eqs) in
  let add th state =
    Printf.printf "%s %d %s\n%!" label (fst state)
      (fst(dest_const(fst(strip_comb(lhand(concl th))))));
    nc_compile_direct state (transform th) in
  let code = time (rev_itlist add eqs) (1,[]) in
  Printf.printf "%s_WORDS %d\n%!" label (fst code);
  fun () -> code;;
