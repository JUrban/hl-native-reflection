needs "../../proof/vm_numeric.ml";;

let NC_CARRY = prove
 (`!a c:int64. val(word_add a c) + 2 EXP 64 * bitval(2 EXP 64 <= val a + val c)
              = val a + val c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_ADD_CASES; DIMINDEX_64; bitval] THEN ARITH_TAC);;

let NC_ADD_PAIR = prove
 (`!a b c d:int64.
    ~(2 EXP 64 <= val b + val d + bitval(2 EXP 64 <= val a + val c))
    ==> nc_num a b + nc_num c d =
        nc_num (word_add a c)
               (word_add (word_add b d) (word(bitval(2 EXP 64 <= val a + val c))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NOT_LE; nc_num] THEN DISCH_TAC THEN
  MP_TAC (SPECL [`a:int64`;`c:int64`] NC_CARRY) THEN
  ASM_SIMP_TAC[VAL_WORD_ADC_CASES; VAL_WORD_BITVAL; BITVAL_BOUND_ALT; DIMINDEX_64] THEN
  ARITH_TAC);;

let NC_PLUS = prove
 (`nc_numeric 0x2db 12 (+)`,
  NC_NUMERIC_TAC THEN
  ASM_CASES_TAC `2 EXP 64 <= val(b:int64) + val(d:int64) +
                              bitval(2 EXP 64 <= val(a:int64) + val(c:int64))` THENL
   [X86_SIM_TAC NC_VM_EXEC (1--3); ALL_TAC] THEN
  ASM_CASES_TAC
   `val(word_sub (word_add (word_add b d) (word(bitval(2 EXP 64 <= val(a:int64) + val(c:int64)))))
        (word 18446744073709551615:int64)) = 0` THENL
   [X86_SIM_TAC NC_VM_EXEC (1--5);
    X86_SIM_TAC NC_VM_EXEC (1--6) THEN DISJ2_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0; VAL_EQ]) THEN ASM_SIMP_TAC[NC_TAG; NC_ADD_PAIR]]);;
