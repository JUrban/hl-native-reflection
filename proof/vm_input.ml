needs "../../proof/vm_start.ml";;

let NC_INPUT_LOOP = prove
 (`!pc stk m x program left s n ts.
    nc_env pc stk m x program s /\
    read RIP s = word(pc+(if left = 0 then 0x9a else 0x2b)) /\
    n + 64 * left <= 16777216 /\ n MOD 32 = 0 /\
    read RBP s = word n /\ read R13 s = word 0 /\ read R8 s = word left /\
    nc_repr (nc_words (nc_hp stk) s) n ts (read RAX s) (read RDX s)
    ==> nc_vm_path stk (nc_final pc (nc_accept program)) s`,
  MAP_EVERY X_GEN_TAC [`pc:num`;`stk:int64`;`m:num`;`x:int64`;`program:num`] THEN
  INDUCT_TAC THEN REWRITE_TAC[NOT_SUC;MULT_CLAUSES;ADD_CLAUSES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC (SPECL [`pc:num`;`stk:int64`;`m:num`;`x:int64`;`program:num`;
      `s:x86state`;`n:num`;`ts:cval`] NC_START_PATH) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `n + 64 <= 16777216` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC (SPECL [`pc:num`;`stk:int64`;`n:num`;`left:num`;`read RAX s`;
                 `read RDX s`] NC_INPUT_STEP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[nc_env] o check (fun th -> fst(strip_comb(concl th)) = `nc_env`)) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[nc_hp]) THEN REWRITE_TAC[nc_hp] THEN NONOVERLAPPING_TAC;
    DISCH_THEN (fun th -> NC_HOP th "u") THEN STRIP_TAC] THEN
  FIRST_ASSUM (MP_TAC o MATCH_MP NC_INPUT_KEEP) THEN DISCH_TAC THEN
  MP_TAC (SPECL [`stk:int64`;`n:num`;`s:x86state`;`u:x86state`;`ts:cval`] NC_INPUT_EFFECT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(X_CHOOSE_TAC `us:cval`)] THEN
  FIRST_X_ASSUM (MATCH_MP_TAC o SPECL [`u:x86state`;`n+64`;`us:cval`]) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_ARITH_TAC; ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV]);;
