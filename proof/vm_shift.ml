needs "../../proof/vm_div.ml";;

let NC_HI_DOUBLE = prove
 (`!b:int64 c. val(word_add (word_add b b) (word(bitval c))) =
      if 2 EXP 64 <= val b + val b + bitval c
      then (val b + val b + bitval c) - 2 EXP 64 else val b + val b + bitval c`,
  REPEAT GEN_TAC THEN
  MP_TAC (ISPECL [`word(bitval c):int64`;`b:int64`;`b:int64`] VAL_WORD_ADC_CASES) THEN
  REWRITE_TAC[VAL_WORD_BITVAL; BITVAL_BOUND_ALT; DIMINDEX_64; GSYM NOT_LT] THEN
  COND_CASES_TAC THEN REWRITE_TAC[]);;

let NC_LO_DOUBLE = prove
 (`!a:int64. val(word_add a a) + 2 EXP 64 * bitval(2 EXP 64 <= val a + val a) =
              2 * val a /\ val(word_add a a) + 1 < 2 EXP 64`,
  GEN_TAC THEN ASM_CASES_TAC `val(a:int64) < 2 EXP 63` THEN MP_TAC(ISPEC `a:int64` VAL_BOUND) THEN
  REWRITE_TAC[VAL_WORD_ADD_CASES; DIMINDEX_64; bitval] THEN ASM_ARITH_TAC);;

let NC_BIT_SUB = prove
 (`!x d i a b c e.
     nc_di x (val(d:int64)) i a b /\
     c = word_add a a /\
     e = word_add (word_add b b) (word(bitval(2 EXP 64 <= val a + val a))) /\
     val d <= val b + val b + bitval(2 EXP 64 <= val a + val a)
     ==> nc_di x (val d) (i+1) (word_add c (word 1)) (word_sub e d)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NC_DI_STEP THEN
  MAP_EVERY EXISTS_TAC [`a:int64`;`b:int64`;`1`] THEN
  ASM_REWRITE_TAC[LE_REFL; MULT_CLAUSES; VAL_WORD_SUB_CASES; NC_HI_DOUBLE] THEN
  MP_TAC (SPEC `a:int64` NC_LO_DOUBLE) THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word_add (word_add a a) (word 1):int64) =
                val(word_add a a:int64)+1` SUBST1_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [VAL_WORD_ADD_CASES] THEN
    ASM_REWRITE_TAC[VAL_WORD_1; DIMINDEX_64]; ALL_TAC] THEN
  MP_TAC (ISPEC `d:int64` VAL_BOUND) THEN
  MP_TAC (SPEC `2 EXP 64 <= val(a:int64) + val a` BITVAL_BOUND) THEN
  FIRST_ASSUM (MP_TAC o CONJUNCT1 o REWRITE_RULE[nc_di]) THEN
  REWRITE_TAC[DIMINDEX_64] THEN REPEAT DISCH_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM_ARITH_TAC);;

let NC_BIT_KEEP = prove
 (`!x d i a b c e.
     nc_di x (val(d:int64)) i a b /\
     c = word_add a a /\
     e = word_add (word_add b b) (word(bitval(2 EXP 64 <= val a + val a))) /\
     val b + val b + bitval(2 EXP 64 <= val a + val a) < val d
     ==> nc_di x (val d) (i+1) c e`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NC_DI_STEP THEN
  MAP_EVERY EXISTS_TAC [`a:int64`;`b:int64`;`0`] THEN
  ASM_REWRITE_TAC[LE_0; MULT_CLAUSES; ADD_CLAUSES; NC_HI_DOUBLE] THEN
  MP_TAC (SPEC `a:int64` NC_LO_DOUBLE) THEN
  MP_TAC (ISPEC `d:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  REPEAT STRIP_TAC THEN ASM_ARITH_TAC);;
