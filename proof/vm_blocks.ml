(* Derived rules used by the translation validator. They refer to the
   actual instruction at each address. Calls have a return continuation
   directly below the arguments. *)
needs "../../proof/vm.ml";;

let NC_BLOCK_ALU = prove
 (`!pr bound pc vs op i j d imm.
     pr pc = (op,i,j,d,imm) /\ 4 <= op
     ==> nc_block pr bound pc vs (SUC pc)
          (CONS (nc_alu op imm (EL i vs) (EL j vs)) (nc_pop d vs))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NC_BLOCK_START THEN
  SUBGOAL_THEN `~(op = 0) /\ ~(op = 1) /\ ~(op = 2) /\ ~(op = 3)`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[nc_step; LET_DEF; LET_END_DEF]);;

let NC_BLOCK_JUMP = prove
 (`!pr bound pc vs imm.
     pr pc = (1,0,0,0,imm)
     ==> nc_block pr bound pc vs imm vs`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NC_BLOCK_START THEN
  ASM_REWRITE_TAC[nc_step; LET_DEF; LET_END_DEF; nc_pop; ARITH]);;

let NC_BLOCK_RETURN = prove
 (`!pr bound pc vs d ret.
     pr pc = (3,0,d,SUC d,0) /\ EL d vs = Cexp_num ret
     ==> nc_block pr bound pc vs ret (CONS (HD vs) (nc_pop (SUC d) vs))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NC_BLOCK_START THEN
  ASM_REWRITE_TAC[nc_step; LET_DEF; LET_END_DEF; ARITH; EL; nc_address]);;

let NC_IF_CASES = prove
 (`!a x y. Cexp_if a x y =
      if Cexp_if a (Cexp_num 1) (Cexp_num 0) = Cexp_num 1 then x else y`,
  MATCH_MP_TAC cval_INDUCT THEN CONJ_TAC THENL
   [INDUCT_TAC; REPEAT GEN_TAC] THEN
  REWRITE_TAC[cexp_if_def; injectivity "cval"; ARITH]);;

let NC_BLOCK_IF = prove
 (`!pr bound pc vs imm a last j x y.
    pr pc = (2,0,0,1,imm) /\
    nc_block pr bound (SUC pc) vs j (CONS x last) /\
    nc_block pr bound imm vs j (CONS y last)
    ==> nc_block pr bound pc (CONS a vs) j (CONS (Cexp_if a x y) last)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nc_block] THEN STRIP_TAC THEN
  INDUCT_TAC THENL [REWRITE_TAC[nc_run]; ALL_TAC] THEN
  DISCH_TAC THEN GEN_REWRITE_TAC LAND_CONV [nc_run] THEN
  ONCE_REWRITE_TAC[NC_IF_CASES] THEN
  ASM_REWRITE_TAC[nc_step; LET_DEF; LET_END_DEF; ARITH; EL; HD;
    prove(`!h t. nc_pop 1 (CONS h t) = t`,
      REWRITE_TAC[ONE;nc_pop;TL])] THEN
  SUBGOAL_THEN `n <= bound` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  COND_CASES_TAC THEN DISCH_TAC THEN MATCH_MP_TAC NC_RUN_MORE THEN
  ASM_MESON_TAC[]);;

let NC_BLOCK_HALT = prove
 (`!pr n pc x vs.
    pr pc = (0,0,0,0,0) /\ nc_run pr n pc (CONS x vs)
    ==> x = Cexp_num 1`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[nc_run] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[nc_step; LET_DEF; LET_END_DEF; EL; HD]);;
