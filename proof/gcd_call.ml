needs "../../proof/gcd.ml";;

let NC_GCD = prove
 (`nc_computes nc_gcd_mc 1 1 1 0 F (\a b r. gcd(a,b) = r)`,
  NC_SMALL_TAC NC_GCD_EXEC THEN
  ASM_CASES_TAC `a < 2 EXP 64 /\ b < 2 EXP 64` THENL
   [ALL_TAC;
    REWRITE_TAC[ensures] THEN REPEAT STRIP_TAC THEN
    UNDISCH_TAC `~(a < 2 EXP 64 /\ b < 2 EXP 64)` THEN
    ASM_MESON_TAC[REWRITE_RULE[DIMINDEX_64] (ISPEC `v:int64` VAL_BOUND)]] THEN
  ENSURES_SEQUENCE_TAC `pc + 6`
    `\s. read RSP s = stackpointer /\
         read (memory :> bytes64 stackpointer) s = returnaddress /\
         read RSI s = z /\ read RAX s = word a /\ read RDX s = word b` THEN
  CONJ_TAC THENL
   [X86_SIM_TAC ~preprocess_tac:(NC_READ_TAC THEN
      SUBGOAL_THEN `read (memory :> bytes64 y) s0 = word b` ASSUME_TAC THENL
       [ASM_MESON_TAC[WORD_VAL]; ALL_TAC]) NC_GCD_EXEC (1--2);
    MP_TAC(ISPECL [`pc:num`; `z:int64`; `stackpointer:int64`; `returnaddress:int64`]
           NC_GCD_LOOP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`a+b:num`;`a:num`;`b:num`]) THEN
    ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]]);;
