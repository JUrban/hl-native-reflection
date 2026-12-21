needs "../../proof/nl_jordan.ml";;
(* SS is a set variable in the planar order proofs. *)
do_list (fun (n,t) -> if t = `:seg_pfx` then hide_constant n) (constants());;
let flyspeck_needs s =
  if s = "trigonometry/trig2.hl" then
    (needs "../nl/nc_trig2.ml"; State_manager.neutralize_state ())
  else flyspeck_needs s;;
let nc_through name =
  let seq = Build.build_sequence_main_statement in
  do_list flyspeck_needs (fst(chop_list (1 + index name seq) seq));;
nc_through "trigonometry/trig2.hl";;
