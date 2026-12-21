needs "../../proof/vm_control.ml";;

let NC_HALT = prove
 (`!pc x h n a b. nc_repr h n x a b ==>
     ensures x86
        (\s. bytes_loaded s (word pc) nc_vm_mc /\ read RIP s = word(pc+0x3bc) /\
             read RAX s = a /\ read RDX s = b)
        (\s. read RIP s = word(pc+0x3cb) \/
             read RIP s = word(pc+0x3d0) /\ read RAX s = word 0 /\ x = Cexp_num 1)
        (MAYCHANGE [RIP; RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  NC_VSTEPS 1 2 THEN NC_VBRANCH_TAC THENL [NC_VFINISH;ALL_TAC] THEN
  NC_VSTEPS 3 4 THEN NC_VBRANCH_TAC THENL [NC_VFINISH;ALL_TAC] THEN
  NC_VSTEPS 5 6 THEN NC_VFINISH THEN DISJ2_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0; VAL_WORD_1; VAL_EQ_0]) THEN
  FIRST_ASSUM (fun th -> MP_TAC(MATCH_MP NC_REPR_CASES th)) THEN
  ASM_REWRITE_TAC[nc_num; NC_TAG; VAL_WORD_0; MULT_CLAUSES; ADD_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let NC_FAIL = prove
 (`!pc. ensures x86
        (\s. bytes_loaded s (word pc) nc_vm_mc /\ read RIP s = word(pc+0x3cb))
        (\s. read RIP s = word(pc+0x3d0) /\ ~(read RAX s = word 0))
        (MAYCHANGE [RIP; RAX] ,, MAYCHANGE [events])`,
  GEN_TAC THEN X86_SIM_TAC NC_VM_EXEC [1] THEN CONV_TAC WORD_REDUCE_CONV);;

let NC_STACK_FULL = prove
 (`!pc. ensures x86
        (\s. bytes_loaded s (word pc) nc_vm_mc /\ read RIP s = word(pc+0x392) /\
             read R12 s = word 16777216)
        (\s. read RIP s = word(pc+0x3cb))
        (MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS] THEN GEN_TAC THEN X86_SIM_TAC NC_VM_EXEC (1--2));;

let NC_HEAP_FULL = prove
 (`!pc. ensures x86
        (\s. bytes_loaded s (word pc) nc_vm_mc /\ read RIP s = word(pc+0x21c) /\
             read RBP s = word 50331584)
        (\s. read RIP s = word(pc+0x3cb))
        (MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS] THEN GEN_TAC THEN X86_SIM_TAC NC_VM_EXEC (1--2));;
