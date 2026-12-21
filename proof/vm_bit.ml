needs "../../proof/vm_shift.ml";;

let NC_BIT = prove
 (`!pc x d i a b.
     nc_di x (val d) i a b
     ==> ensures x86
        (\s. bytes_loaded s (word pc) nc_vm_mc /\
             read RIP s = word(pc+0x363) /\ read R8 s = d /\
             read RAX s = a /\ read RDX s = b)
        (\s. read RIP s = word(pc+0x376) /\
             nc_di x (val d) (i+1) (read RAX s) (read RDX s))
        (MAYCHANGE [RIP; RAX; RDX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `2 EXP 64 <= val(b:int64) + val b + bitval(2 EXP 64 <= val(a:int64) + val a)` THENL
   [X86_SIM_TAC NC_VM_EXEC (1--5);
    ASM_CASES_TAC `val(word_add (word_add b b) (word(bitval(2 EXP 64 <= val(a:int64) + val a))):int64) < val(d:int64)` THENL
     [X86_SIM_TAC NC_VM_EXEC (1--5);
      X86_SIM_TAC NC_VM_EXEC (1--7)]] THENL
   [MATCH_MP_TAC NC_BIT_SUB;
    MATCH_MP_TAC NC_BIT_KEEP;
    MATCH_MP_TAC NC_BIT_SUB] THEN
  MAP_EVERY EXISTS_TAC [`a:int64`;`b:int64`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `d:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[NC_HI_DOUBLE]) THEN ASM_ARITH_TAC);;
