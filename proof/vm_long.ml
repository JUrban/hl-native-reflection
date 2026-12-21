needs "../../proof/vm_bit.ml";;

let NC_LONG = prove
 (`!pc d a b.
     val b < val d ==>
     ensures x86
        (\s. bytes_loaded s (word pc) nc_vm_mc /\
             read RIP s = word(pc+0x35e) /\ read R8 s = d /\
             read RAX s = a /\ read RDX s = b)
        (\s. read RIP s = word(pc+0x37a) /\
             read RAX s = word((val a + 2 EXP 64 * val b) DIV val d) /\
             read RDX s = word((val a + 2 EXP 64 * val b) MOD val d))
        (MAYCHANGE [RIP; RAX; RCX; RDX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC `x = val(a:int64) + 2 EXP 64 * val(b:int64)` THEN
  ENSURES_WHILE_PUP_TAC `64` `pc + 0x363` `pc + 0x378`
   `\i s. (read R8 s = d /\ read RCX s = word(64-i) /\
           nc_di x (val d) i (read RAX s) (read RDX s)) /\
          (read ZF s <=> i = 64)` THEN
  REWRITE_TAC[ARITH] THEN REPEAT CONJ_TAC THENL
   [X86_SIM_TAC NC_VM_EXEC [1] THEN EXPAND_TAC "x" THEN ASM_SIMP_TAC[NC_DI_START];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    MP_TAC (MATCH_MP (REWRITE_RULE[SOME_FLAGS] (SPECL
       [`pc:num`;`x:num`;`d:int64`;`i:num`;`read RAX s0`;`read RDX s0`] NC_BIT))
       (ASSUME `nc_di x (val (d:int64)) i (read RAX s0) (read RDX s0)`)) THEN
    X86_BIGSTEP_TAC NC_VM_EXEC "s1" THEN
    X86_STEPS_TAC NC_VM_EXEC [2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `1 <= 64-i /\ 64-i < 2 EXP 64 /\ 64-i-1 < 2 EXP 32` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `word_sub (word(64-i)) (word 1):int32 = word(64-i-1)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[WORD_SUB]; ALL_TAC] THEN
    ASM_SIMP_TAC[WORD_ZX_WORD; VAL_WORD; DIMINDEX_64; DIMINDEX_32; MOD_LT;
      ARITH_RULE `64-(i+1) = 64-i-1`] THEN ASM_ARITH_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN X86_SIM_TAC NC_VM_EXEC [1];
    X86_SIM_TAC NC_VM_EXEC [1] THEN
    FIRST_ASSUM (fun th -> REWRITE_TAC[MATCH_MP NC_DI_END th; WORD_VAL])]);;
