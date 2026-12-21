needs "../../proof/vm_numeric.ml";;

let NC_LT_BORROW = prove
 (`!a b c d:int64.
    (val b < val d + bitval(val a < val c) <=>
     nc_num a b < nc_num c d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nc_num; bitval] THEN
  MP_TAC(ISPEC `a:int64` VAL_BOUND) THEN MP_TAC(ISPEC `c:int64` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_64] THEN
  ASM_CASES_TAC `val(b:int64) = val(d:int64)` THENL
   [ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ASM_CASES_TAC `val(b:int64) < val(d:int64)` THEN ASM_ARITH_TAC]);;

let NC_LESS = prove
 (`nc_numeric 0x2ca 11 (\x y. if x < y then 1 else 0)`,
  NC_NUMERIC_TAC THEN
  REWRITE_TAC[GSYM NC_LT_BORROW] THEN
  ASM_CASES_TAC `val(b:int64) < val(d:int64) + bitval(val(a:int64) < val(c:int64))` THENL
   [NC_NUMERIC_SIM 5; NC_NUMERIC_SIM 7]);;
