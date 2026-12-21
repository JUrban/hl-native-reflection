needs "../../proof/tame_table.ml";;

(* Every intermediate theorem may depend on the exact table run required
   by the pruning proof. Discharge this premise before exporting coverage. *)
let tabprop18 = ASSUME `tabprop 18`;;
let nc_table_prove (tm,tac) =
  let th = TAC_PROOF(([],tm),tac) in
  if not (subset (hyp th) [concl tabprop18]) then
    failwith "nc_table_prove: unexpected assumption";
  EQ_MP (ALPHA (concl th) tm) th;;
needs "../tame/layb11.ml";;
needs "../tame/layb12.ml";;
needs "../tame/tame2d_gen.ml";;
needs "../tame/layb13.ml";;
needs "../tame/sp_tame4_gen.ml";;
needs "../tame/sp_layb14.ml";;
needs "../tame/sp_layb15.ml";;
needs "../tame/sp_tame5_gen.ml";;
needs "../tame/sp_layb16.ml";;
needs "../tame/sp_tame6_gen.ml";;
needs "../tame/sp_layb17.ml";;
needs "../tame/sp_tame7_gen.ml";;
needs "../tame/sp_layb18.ml";;
needs "../tame/walk7.ml";;
