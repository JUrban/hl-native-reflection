(* The combined register holds the high partial remainder, unread bits
   of the dividend, and the low quotient bits. The mixed radix identity
   avoids extracting slices of the quotient at every iteration. *)
needs "../../proof/vm_code.ml";;

let nc_di = new_definition
 `nc_di x d i (a:int64) (b:int64) <=>
    val b < d /\ ?q. q < 2 EXP i /\
    val a + 2 EXP 64 * (val b + q*d) = 2 EXP i * x + q`;;

let NC_DI_START = prove
 (`!a b:int64 d. val b < d ==> nc_di (val a + 2 EXP 64 * val b) d 0 a b`,
  REWRITE_TAC[nc_di] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `0` THEN REWRITE_TAC[EXP; MULT_CLAUSES; ADD_CLAUSES; ARITH]);;

let NC_DI_STEP = prove
 (`!x d i a b c e t.
     nc_di x d i a b /\ val(e:int64) < d /\ t <= 1 /\
     val(c:int64) + 2 EXP 64 * (val e + t*d) =
       2 * (val a + 2 EXP 64 * val b) + t
     ==> nc_di x d (i+1) c e`,
  REWRITE_TAC[nc_di] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `2*q+t` THEN REWRITE_TAC[EXP_ADD; EXP_1] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB; GSYM MULT_ASSOC] THEN ASM_ARITH_TAC]);;

let NC_DI_END = prove
 (`!x d a b. nc_di x d 64 a b ==> x DIV d = val a /\ x MOD d = val b`,
  REWRITE_TAC[nc_di] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC DIVMOD_UNIQ THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC (ISPEC `a:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  DISCH_TAC THEN SUBGOAL_THEN `x = val(b:int64)+q*d` ASSUME_TAC THENL
   [ASM_ARITH_TAC; SUBGOAL_THEN `val(a:int64) = q` SUBST1_TAC THEN ASM_ARITH_TAC]);;
