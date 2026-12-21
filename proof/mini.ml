(* k equal boxes cover [0,1] at scale S=2*k. On box i the two factors
   have midpoints m and S-m and both have radius one. The product has
   midpoint m*(S-m) and radius m+(S-m)+1 = S+1, in scale S^2. *)
needs "../../proof/contract.ml";;

let nc_box = new_definition
 `nc_box k i = (2*i+1)*(2*k-(2*i+1)) + 2*k + 1`;;

let nc_max = new_recursive_definition num_RECURSION
 `(nc_max k 0 = 0) /\
  (nc_max k (SUC i) = MAX (nc_max k i) (nc_box k i))`;;

let NC_BOX_HIGH = prove
 (`!k i. i < k ==>
   &(nc_box k i) = (&(2*i) + &2) * (&(2*k) - &(2*i)):real`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2*i+1 <= 2*k` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[nc_box; GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_ADD;
               GSYM REAL_OF_NUM_SUB] THEN REAL_ARITH_TAC);;

let NC_BOX_SOUND = prove
 (`!k i t. i < k /\ &(2*i) <= t /\ t <= &(2 * SUC i)
           ==> t * (&(2*k) - t) <= &(nc_box k i)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&(2 * SUC i) <= &(2*k):real` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[NC_BOX_HIGH] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_SUC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_SUC]) THEN
  ASM_REAL_ARITH_TAC);;

let NC_COVER = prove
 (`!k n t. n <= k /\ &0 <= t /\ t <= &(2*n)
           ==> t * (&(2*k) - t) <= &(nc_max k n)`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[nc_max; MULT_CLAUSES] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `t = &0` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    X_GEN_TAC `t:real` THEN STRIP_TAC THEN REWRITE_TAC[nc_max] THEN
    ASM_CASES_TAC `t <= &(2*n)` THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&(nc_max k n):real` THEN
      CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
                      ASM_ARITH_TAC; REWRITE_TAC[REAL_OF_NUM_LE] THEN ARITH_TAC];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&(nc_box k n):real` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NC_BOX_SOUND THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_OF_NUM_LE] THEN ARITH_TAC]]]);;

let NC_MR_SOUND = prove
 (`!k r. nc_max k k = r ==>
    !x. &0 <= x /\ x <= &1 ==> (&(2*k)) pow 2 * (x * (&1-x)) <= &r`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num`; `k:num`; `&(2*k)*x:real`] NC_COVER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LE_REFL; REAL_LE_MUL; REAL_POS] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    ASM_SIMP_TAC[REAL_LE_LMUL; REAL_POS];
    REAL_ARITH_TAC]);;

(* Keep evaluation of the maximum separate from this final comparison. *)
let NC_MINI_FINISH = prove
 (`!r. nc_max 8192 8192 = r /\ 10000*r < 2501*(2*8192) EXP 2 ==>
    !x. &0 <= x /\ x <= &1 ==> x * (&1-x) < &2501 / &10000`,
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP NC_MR_SOUND)
     (MP_TAC o GEN_REWRITE_RULE I [GSYM REAL_OF_NUM_LT])) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
  DISCH_TAC THEN DISCH_TAC THEN GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
  ASM_REAL_ARITH_TAC);;
