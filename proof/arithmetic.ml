(* The generic s2n routines already have exactly the six-register interface.
   Bound the operands using the representation, so the final equality needs
   neither modular arithmetic nor an extra theorem about the concrete data. *)
needs "../../proof/s2n.ml";;

let NC_ADD_BOUND = prove
 (`!m n p a b. m < p /\ n < p /\ a < 2 EXP (64*m) /\ b < 2 EXP (64*n)
                ==> a+b < 2 EXP (64*p)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LTE_TRANS THEN
  EXISTS_TAC `2 EXP (64*m) + 2 EXP (64*n)` THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2 EXP (64*p-1) + 2 EXP (64*p-1)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LE_ADD2 THEN REWRITE_TAC[LE_EXP] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_ARITH_TAC;
    GEN_REWRITE_TAC LAND_CONV [GSYM MULT_2] THEN
    REWRITE_TAC[GSYM(CONJUNCT2 EXP); LE_EXP] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC]);;

let NC_MUL_BOUND = prove
 (`!m n p a b. m+n <= p /\ a < 2 EXP (64*m) /\ b < 2 EXP (64*n)
                ==> a*b < 2 EXP (64*p)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LTE_TRANS THEN
  EXISTS_TAC `2 EXP (64*m) * 2 EXP (64*n)` THEN
  ASM_SIMP_TAC[LT_MULT2; GSYM EXP_ADD; LE_EXP] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let NC_WEAKEN = prove
 (`!step (P:A->bool) Q C. ensures step P Q C ==>
      !Q' C'. (!s. Q s ==> Q' s) /\ C subsumed C'
              ==> ensures step P Q' C'`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC `C:A->A->bool` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
  EXISTS_TAC `Q:A->bool` THEN ASM_REWRITE_TAC[]);;

let NC_ARITH_INIT_TAC =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `m < 2 EXP 64 /\ n < 2 EXP 64 /\ p < 2 EXP 64`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[nc_computes; nc_layout; WORD_SUB_0; ADD_CLAUSES;
                  ARITH_RULE `48 + 8 = 56`; ALLPAIRS; ALL] THEN
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `a < 2 EXP (64*m) /\ b < 2 EXP (64*n)` THENL
   [ALL_TAC;
    REWRITE_TAC[ensures] THEN REPEAT STRIP_TAC THEN
    UNDISCH_TAC `~(a < 2 EXP (64*m) /\ b < 2 EXP (64*n))` THEN
    ASM_MESON_TAC[BIGNUM_FROM_MEMORY_BOUND]];;

let NC_ARITH_APPLY_TAC th =
  MP_TAC th THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT; ALLPAIRS; ALL] THEN
  TRY(ANTS_TAC THENL [ASM_MESON_TAC[NONOVERLAPPING_SYM]; ALL_TAC]) THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP NC_WEAKEN) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[lowdigits] THEN ASM_SIMP_TAC[MOD_LT] THEN MESON_TAC[];
    REWRITE_TAC[SUBSUMED_REFL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    SUBSUMED_MAYCHANGE_TAC];;

let NC_ADD = prove
 (`!m n p. m < p /\ n < p /\ p < 2 EXP 64
       ==> nc_computes bignum_add_mc m n p 0 F (\a b r. a+b = r)`,
  NC_ARITH_INIT_TAC THEN
  SUBGOAL_THEN `a+b < 2 EXP (64*p)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NC_ADD_BOUND]; ALL_TAC] THEN
  NC_ARITH_APPLY_TAC
    (ISPECL [`word p:int64`;`z:int64`;`word m:int64`;`x:int64`;`a:num`;
            `word n:int64`;`y:int64`;`b:num`;`pc:num`;`stackpointer:int64`;
            `returnaddress:int64`] BIGNUM_ADD_SUBROUTINE_CORRECT));;

let NC_MUL = prove
 (`!m n p. m+n <= p /\ p < 2 EXP 64
       ==> nc_computes bignum_mul_mc m n p 48 F (\a b r. a*b = r)`,
  NC_ARITH_INIT_TAC THEN
  SUBGOAL_THEN `a*b < 2 EXP (64*p)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NC_MUL_BOUND]; ALL_TAC] THEN
  NC_ARITH_APPLY_TAC
    (ISPECL [`word p:int64`;`word m:int64`;`word n:int64`;`z:int64`;
             `x:int64`;`y:int64`;`a:num`;`b:num`;`pc:num`;`stackpointer:int64`;
             `returnaddress:int64`] BIGNUM_MUL_SUBROUTINE_CORRECT));;
