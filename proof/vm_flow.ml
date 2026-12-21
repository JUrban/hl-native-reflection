needs "../../proof/vm_numeric.ml";;

(* Split on the actual branch condition from the decoded instruction.
   Only the RIP equation changes. Keep the condition as a separate fact. *)
let NC_VBRANCH_TAC =
  FIRST_X_ASSUM (fun th ->
    let l,r = dest_eq(concl th) in
    if not(is_cond r && rator l = `read RIP`) then failwith "NC_VBRANCH_TAC"
    else MP_TAC th THEN COND_CASES_TAC THEN DISCH_TAC);;

let NC_VSTEPS i j = X86_STEPS_TAC NC_VM_EXEC (i--j);;
let NC_VFINISH = ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;
