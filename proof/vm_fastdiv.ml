needs "../../proof/vm_numeric.ml";;

let NC_FAST_DIV_TAC =
  REWRITE_TAC[SOME_FLAGS; nc_num_out] THEN REPEAT GEN_TAC THEN
  X86_SIM_TAC NC_VM_EXEC (1--3) THEN DISJ2_TAC THEN
  REWRITE_TAC[nc_num; GSYM VAL_EQ; NC_TAG; VAL_WORD_USHR] THEN
  MP_TAC(ISPEC `b:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  SIMP_TAC[REWRITE_RULE[DIMINDEX_64] (ISPEC `b:int64` VAL_WORD_SUBWORD_JOIN_FULL); ARITH] THEN
  CONV_TAC WORD_REDUCE_CONV THEN ARITH_TAC;;

let NC_HALF = prove
 (`!pc a b.
     ensures x86
        (\s. bytes_loaded s (word pc) nc_vm_mc /\
             read RIP s = word(pc+0x348) /\ read RAX s = a /\ read RDX s = b)
        (\s. nc_num_out pc (nc_num a b DIV 2) s)
        (MAYCHANGE [RIP; RAX; RDX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  NC_FAST_DIV_TAC);;

let NC_DIV_SCALE = prove
 (`!pc a b.
     ensures x86
        (\s. bytes_loaded s (word pc) nc_vm_mc /\
             read RIP s = word(pc+0x33d) /\ read RAX s = a /\ read RDX s = b)
        (\s. nc_num_out pc (nc_num a b DIV 1099511627776) s)
        (MAYCHANGE [RIP; RAX; RDX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  NC_FAST_DIV_TAC);;
