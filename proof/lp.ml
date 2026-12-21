(* The interface for an infeasibility witness after row generation.
   The row and column sets need not be intervals or share an index type. *)
let nc_lp_refutes = new_definition
 `nc_lp_refutes (rows:A->bool) (cols:B->bool) a b w <=>
    FINITE rows /\ FINITE cols /\
    (!i. i IN rows ==> &0 <= w i) /\
    (!j. j IN cols ==> sum rows (\i. w i * a i j) = &0) /\
    sum rows (\i. w i * b i) < &0`;;

let NC_LP_REFUTES = prove
 (`!rows:A->bool cols:B->bool a b w.
    nc_lp_refutes rows cols a b w
    ==> ~(?x. !i. i IN rows ==> sum cols (\j. a i j * x j) <= b i)`,
  REWRITE_TAC[nc_lp_refutes] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISCH_THEN(X_CHOOSE_TAC `x:B->real`) THEN
  SUBGOAL_THEN
   `sum rows (\i:A. w i * sum cols (\j:B. a i j * x j)) <=
    sum rows (\i. w i * b i)` MP_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  PURE_REWRITE_TAC[GSYM SUM_LMUL] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN
  MP_TAC (ISPECL [`\i:A j:B. (w i * a i j) * x j:real`;`rows:A->bool`;`cols:B->bool`]
                 SUM_SWAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[SUM_RMUL] THEN
  SUBGOAL_THEN `sum cols (\j:B. sum rows (\i:A. w i * a i j) * x j) = &0`
   SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_EQ_0 THEN ASM_SIMP_TAC[REAL_MUL_LZERO];
    ASM_REAL_ARITH_TAC]);;
