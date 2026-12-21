needs "../../proof/vm_input.ml";;

let NC_INPUT_CHECK = prove
 (`!pc len. len < 2 EXP 64 ==>
    ensures x86
        (\s. bytes_loaded s (word pc) nc_vm_mc /\ read RIP s = word(pc+0x19) /\
             read R8 s = word len)
        (\s. read RIP s = word(pc+0x3cb) \/
             len <= 262144 /\ read RIP s = word(pc+(if len = 0 then 0x9a else 0x2b)))
        (MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT STRIP_TAC THEN VAL_INT64_TAC `len:num` THEN
  ENSURES_INIT_TAC "s0" THEN NC_VSTEPS 1 2 THEN NC_VBRANCH_TAC THENL
   [NC_VFINISH;ALL_TAC] THEN
  NC_VSTEPS 3 4 THEN NC_VFINISH THEN DISJ2_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;ASSUME `val(word len:int64) = len`]) THEN
  RULE_ASSUM_TAC (CONV_RULE WORD_REDUCE_CONV) THEN
  CONJ_TAC THENL [ASM_ARITH_TAC;COND_CASES_TAC THEN ASM_REWRITE_TAC[]]);;

let NC_AFTER_SETUP = prove
 (`!pc stk m x program len s.
    len < 2 EXP 64 /\ nc_env pc stk m x program s /\
    read RIP s = word(pc+0x19) /\ read RBP s = word 0 /\ read R13 s = word 0 /\
    read RAX s = word 0 /\ read RDX s = word 0 /\ read R8 s = word len
    ==> nc_vm_path stk (nc_final pc (nc_accept program)) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  NC_USE (SPECL [`pc:num`;`len:num`] NC_INPUT_CHECK) "u" THEN
  STRIP_TAC THENL [NC_REJECT_TAC;ALL_TAC] THEN
  MATCH_MP_TAC (SPECL [`pc:num`;`stk:int64`;`m:num`;`x:int64`;`program:num`;`len:num`;
      `u:x86state`;`0`;`Cexp_num 0`] NC_INPUT_LOOP) THEN
  ASM_REWRITE_TAC[nc_repr; NC_TAG;VAL_WORD_0;MULT_CLAUSES;ADD_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN ASM_ARITH_TAC);;

let NC_BODY = prove
 (`!pc stk m x program len.
    m < 2 EXP 64 /\ len < 2 EXP 64 /\
    nonoverlapping (word pc,987) (nc_hp stk,67108816) /\
    nonoverlapping (x,8*m) (nc_hp stk,67108816)
    ==> ensures x86
        (\s. bytes_loaded s (word pc) nc_vm_mc /\ read RIP s = word(pc+0x19) /\
             read RSP s = stk /\ read R15 s = x /\ read R14 s = word m /\
             read RBP s = word 0 /\ read R13 s = word 0 /\ read RAX s = word 0 /\
             read RDX s = word 0 /\ read R8 s = word len /\
             bignum_from_memory (x,m) s = program)
        (\s. read RIP s = word(pc+0x3d0) /\ (read RAX s = word 0 ==> nc_accept program))
        (nc_frame stk)`,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (REWRITE_RULE[nc_vm_path;nc_final] (SPECL [`pc:num`;`stk:int64`;`m:num`;
       `x:int64`;`program:num`;`len:num`;`s:x86state`] NC_AFTER_SETUP)) THEN
  ASM_REWRITE_TAC[nc_env]);;
