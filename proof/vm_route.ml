needs "../../proof/vm_flow.ml";;

let nc_route = new_definition
 `nc_route op b d =
    if op = 5 then 0x392 else if op = 6 then 0x21c else
    if op = 7 then 0x25c else if op = 8 then 0x27b else
    if op = 4 then 0x212 else if op = 3 then 0x1ef else
    if op = 2 then 0x1d8 else if op = 1 then 0x1e7 else
    if op = 0 then 0x3bc else if op = 9 then 0x29a else
    if op = 10 then 0x2a9 else
    if b = nc_pair_tag then 0x3cb else if d = nc_pair_tag then 0x3cb else
    if op = 11 then 0x2ca else if op = 12 then 0x2db else
    if op = 13 then 0x2f6 else if op = 14 then 0x307 else
    if op = 15 then 0x315 else if op = 16 then 0x315 else 0x3cb`;;

let NC_ROUTE_END =
  ENSURES_FINAL_STATE_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0; ASSUME `val(word_zx(word op:int64):int32) = op`]) THEN
  RULE_ASSUM_TAC (CONV_RULE WORD_REDUCE_CONV) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[GSYM (CONJUNCT1 (CONJUNCT2 NC_TAG)); VAL_EQ] o
                  REWRITE_RULE[]) THEN
  ASM_REWRITE_TAC[nc_route] THEN CONV_TAC NUM_REDUCE_CONV;;

let rec NC_ROUTE_TAC i =
  if i = 39 then NC_VSTEPS i i THEN NC_ROUTE_END
  else NC_VSTEPS i (i+1) THEN NC_VBRANCH_TAC THENL
       [NC_ROUTE_END; NC_ROUTE_TAC (i+2)];;

let NC_ROUTE = prove
 (`!pc op b d.
    op < 256 ==>
    ensures x86
      (\s. bytes_loaded s (word pc) nc_vm_mc /\ read RIP s = word(pc+0x12f) /\
           read RDI s = word op /\ read RDX s = b /\ read R9 s = d)
      (\s. read RIP s = word(pc + nc_route op b d))
      (MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word_zx (word op:int64):int32) = op` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT; ARITH_RULE `op < 256 ==> op < 2 EXP 64 /\ op < 2 EXP 32`];
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN NC_ROUTE_TAC 1);;
