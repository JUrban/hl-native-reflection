needs "../../proof/vm_return.ml";;
needs "../../proof/vm_select.ml";;

(* The environment is fixed from the end of the prologue until the first
   instruction of the epilogue. Stack and pair traffic is wholly inside
   the 64 MiB reservation, below the six saved registers. *)
let nc_frame = new_definition
 `nc_frame stk =
   (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; RBP; RSI; RDI; R8; R9; R10; R11; R12; R13] ,,
    MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes(nc_hp stk,67108816)])`;;

let nc_env = new_definition
 `nc_env pc stk m x program s <=>
   m < 2 EXP 64 /\
   nonoverlapping (word pc,987) (nc_hp stk,67108816) /\
   nonoverlapping (x,8*m) (nc_hp stk,67108816) /\
   bytes_loaded s (word pc) nc_vm_mc /\ read RSP s = stk /\
   read R15 s = x /\ read R14 s = word m /\
   bignum_from_memory (x,m) s = program`;;

let nc_vm_path = new_definition
 `nc_vm_path stk goal s <=>
    eventually x86 (\t. goal t /\ nc_frame stk s t) s`;;

let NC_FRAME_REFL = prove
 (`!stk s. nc_frame stk s s`,
  REPEAT GEN_TAC THEN MP_TAC (prove(
    `!stk. (=) subsumed nc_frame stk`,
    GEN_TAC THEN REWRITE_TAC[nc_frame;SOME_FLAGS] THEN SUBSUMED_ID_MAYCHANGE_TAC)) THEN
  REWRITE_TAC[subsumed] THEN DISCH_THEN(MP_TAC o SPECL [`stk:int64`;`s:x86state`;`s:x86state`]) THEN
  REWRITE_TAC[]);;

let NC_FRAME_JOIN = prove
 (`!stk s t u. nc_frame stk s t /\ nc_frame stk t u ==> nc_frame stk s u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `nc_frame stk ,, nc_frame stk = nc_frame stk`
     (fun th -> GEN_REWRITE_TAC (RATOR_CONV o RATOR_CONV) [SYM th]) THENL
   [REWRITE_TAC[nc_frame;SOME_FLAGS] THEN MAYCHANGE_IDEMPOT_TAC;
    REWRITE_TAC[seq] THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]]);;

let NC_CODE_READ = prove
 (`!pc s. read (memory :> bytelist (pc,987)) s =
          bytelist_of_num 987 (read (memory :> bytes(pc,987)) s)`,
  REWRITE_TAC[bytelist;READ_COMPONENT_COMPOSE;read;through]);;

let NC_ENV_KEEP = prove
 (`!pc stk m x program s t.
    nc_env pc stk m x program s /\ nc_frame stk s t
    ==> nc_env pc stk m x program t`,
  REWRITE_TAC[nc_env;nc_frame;nc_hp;bytes_loaded;NC_CODE_READ;fst NC_VM_EXEC;BIGNUM_FROM_MEMORY_BYTES;
              SOME_FLAGS;MAYCHANGE;SEQ_ID] THEN
  REWRITE_TAC[GSYM SEQ_ASSOC] THEN
  PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN CONV_TAC (TOP_DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[ASSIGNS_THM;LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
  W(fun (asl,_) ->
    let ths = map snd asl in
    REPEAT CONJ_TAC THEN
    CONV_TAC(LAND_CONV(COMPONENTS_READ_OVER_WRITE_ORTHOGONAL_CONV
      (NONOVERLAPPING_DRIVERS ths,FILTER_CANONIZE_ASSUMPTIONS ths)))) THEN ASM_REWRITE_TAC[]);;
