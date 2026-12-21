needs "../../proof/vm_token.ml";;

let NC_START = prove
 (`!pc. ensures x86
        (\s. bytes_loaded s (word pc) nc_vm_mc /\ read RIP s = word(pc+0x9a))
        (\s. read RIP s = word(pc+0x392) /\ read R12 s = word 0 /\
             read RBX s = word 281474976710656)
        (MAYCHANGE [RIP; RBX; R12] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS] THEN GEN_TAC THEN X86_SIM_TAC NC_VM_EXEC (1--3));;

let nc_accept = new_definition
 `nc_accept program <=> ?tokens fuel. nc_run (nc_fetch program) fuel 0 [tokens]`;;

let NC_START_PATH = prove
 (`!pc stk m x program s n ts.
    nc_env pc stk m x program s /\ read RIP s = word(pc+0x9a) /\
    n <= 16777216 /\ n MOD 32 = 0 /\ read RBP s = word n /\ read R13 s = word 0 /\
    nc_repr (nc_words (nc_hp stk) s) n ts (read RAX s) (read RDX s)
    ==> nc_vm_path stk (nc_final pc (nc_accept program)) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  NC_HOP (SPEC `pc:num` NC_START) "u" THEN STRIP_TAC THEN
  MATCH_MP_TAC (SPECL [`pc:num`;`stk:int64`;`m:num`;`x:int64`;`program:num`;
      `281474976710656`;`0`;`[]:cval list`;`nc_accept program`;`n:num`;`ts:cval`;
      `u:x86state`] NC_PUSH_PATH) THEN
  ASM_REWRITE_TAC[nc_vm_stack;nc_frames;LENGTH;MULT_CLAUSES;ARITH] THEN
  CONJ_TAC THENL [ALL_TAC;ASM_ARITH_TAC] THEN
  MP_TAC (SPECL [`pc:num`;`stk:int64`;`m:num`;`x:int64`;`program:num`;
      `281474976710655`] NC_VM_LOOP) THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[nc_accept] THEN MESON_TAC[]);;
