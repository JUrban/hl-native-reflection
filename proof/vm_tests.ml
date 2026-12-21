needs "../../proof/vm_handlers.ml";;

let NC_HIGH_UNIQUE = prove
 (`!x h n a b c d. nc_repr h n x a b /\ nc_repr h n x c d ==> b = d`,
  MATCH_MP_TAC cval_INDUCT THEN REWRITE_TAC[nc_repr] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN
    MP_TAC (ISPEC `a':int64` VAL_BOUND) THEN MP_TAC (ISPEC `c:int64` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC;
    MESON_TAC[]]);;

let NC_SAME_HIGH = prove
 (`!h n x y a b c. nc_repr h n x a b /\ nc_repr h n y c b /\ ~(b = nc_pair_tag)
                    ==> (x = y <=> a = c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `x = Cexp_num(nc_num a b) /\ y = Cexp_num(nc_num c b)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[NC_FROM_NUM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[injectivity "cval"; nc_num; EQ_ADD_RCANCEL; VAL_EQ]);;

let NC_ISPAIR_REPR = prove
 (`!x h n a b. nc_repr h n x a b ==>
     Cexp_ispair x = Cexp_num(if b = nc_pair_tag then 1 else 0)`,
  MATCH_MP_TAC cval_INDUCT THEN
  REWRITE_TAC[nc_repr; cexp_ispair_def; ARITH] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let NC_TEST_TAC =
  REWRITE_TAC[nc_handler;SOME_FLAGS] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0";;

let NC_FINAL_BOOL i j =
  NC_VSTEPS i j THEN ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[nc_value_out; nc_alu; ARITH] THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN ASM_REWRITE_TAC[nc_repr; NC_TAG; VAL_WORD_0; VAL_WORD_1; ARITH] THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV;;

let NC_ISPAIR = prove
 (`nc_handler 0x29a 9`,
  NC_TEST_TAC THEN
  SUBGOAL_THEN `Cexp_ispair x = Cexp_num(if b = nc_pair_tag then 1 else 0)`
    (fun th -> REWRITE_TAC[nc_alu; ARITH; th]) THENL
   [ASM_MESON_TAC[NC_ISPAIR_REPR]; ALL_TAC] THEN
  REWRITE_TAC[NC_TAG] THEN
  NC_VSTEPS 1 2 THEN NC_VBRANCH_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0; VAL_EQ]) THENL
   [NC_FINAL_BOOL 3 4; NC_FINAL_BOOL 3 6]);;
