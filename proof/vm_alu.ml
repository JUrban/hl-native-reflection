needs "../../proof/vm_route.ml";;
needs "../../proof/vm_equal.ml";;

let NC_ALU_COVER = prove
 (`!op b d. 9 <= op ==>
    nc_route op b d = 0x3cb \/
    nc_handler (nc_route op b d) op /\
      (op < 11 \/ ~(b = nc_pair_tag) /\ ~(d = nc_pair_tag))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nc_route] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[ARITH]) THEN
  ASM_REWRITE_TAC (ARITH::NC_ISPAIR::NC_EQUAL::NC_ARITH_HANDLERS) THEN ASM_ARITH_TAC);;

let NC_SIMPLE_HANDLER = prove
 (`!pc op x y a b c d h n imm.
    9 <= op /\ nc_repr h n x a b /\ nc_repr h n y c d ==>
    ensures x86
        (\s. bytes_loaded s (word pc) nc_vm_mc /\
             read RIP s = word(pc + nc_route op b d) /\ read RDI s = word op /\
             read RAX s = a /\ read RDX s = b /\ read R8 s = c /\ read R9 s = d)
        (nc_value_out pc h n (nc_alu op imm x y))
        (MAYCHANGE [RIP; RAX; RCX; RDX; R9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`op:num`;`b:int64`;`d:int64`] NC_ALU_COVER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
    (CONJUNCTS_THEN2 (ASSUME_TAC o REWRITE_RULE[nc_handler]) ASSUME_TAC)) THENL
   [REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[nc_value_out];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;
