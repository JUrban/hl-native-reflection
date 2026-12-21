needs "../../proof/vm_access.ml";;

let NC_FETCH = prove
 (`!pc x m ip fuel program.
    m < 2 EXP 64 /\ ip < 2 EXP 64 /\ SUC fuel < 2 EXP 64
    ==> ensures x86
        (\s. bytes_loaded s (word pc) nc_vm_mc /\ read RIP s = word(pc+0xac) /\
             read R15 s = x /\ read R14 s = word m /\ read R13 s = word ip /\
             read RBX s = word(SUC fuel) /\ bignum_from_memory (x,m) s = program)
        (\s. read RIP s = word(pc+0x3cb) \/
             read RIP s = word(pc+0xc5) /\ 0 < fuel /\ ip < m /\
             read RBX s = word fuel /\ read R13 s = word(SUC ip) /\
             nc_fetch program ip = nc_decode(val(read R10 s)))
        (MAYCHANGE [RIP; RBX; R13; R10] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  ASM_CASES_TAC `ip < m` THENL
   [SUBGOAL_THEN `read (memory :> bytes64(word_add x (word (8 * val(word ip:int64))))) s0 =
                     word(bigdigit program ip)` ASSUME_TAC THENL
     [EXPAND_TAC "program" THEN ASM_SIMP_TAC[BIGDIGIT_BIGNUM_FROM_MEMORY; VAL_WORD;
        DIMINDEX_64; MOD_LT; WORD_VAL]; ALL_TAC];ALL_TAC] THEN
  NC_VSTEPS 1 2 THEN NC_VBRANCH_TAC THEN TRY (NC_VFINISH THEN NO_TAC) THEN
  NC_VSTEPS 3 4 THEN NC_VBRANCH_TAC THEN TRY (NC_VFINISH THEN NO_TAC) THEN
  NC_VSTEPS 5 6 THEN NC_VFINISH THEN
  UNDISCH_TAC `~(val(word m:int64) <= val(word ip:int64))` THEN
  UNDISCH_TAC `~(val(word_sub (word(SUC fuel)) (word 1):int64) = 0)` THEN
  ASM_SIMP_TAC[VAL_WORD_SUB_EQ_0;VAL_WORD;DIMINDEX_64;MOD_LT;nc_fetch;
               BIGDIGIT_BOUND; GSYM NOT_LT;
               WORD_RULE `word_sub (word(SUC n)) (word 1):int64 = word n`;
               WORD_RULE `word_add (word i) (word 1):int64 = word(SUC i)`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;
