needs "../../proof/vm_blocks.ml";;

(* The entry jump consumes one step. The body may apply a recursive call
   rule already proved at a smaller bound. Thus no termination argument
   about the untrusted instruction stream is needed for partial correctness. *)
let NC_BLOCK_ZERO = prove
 (`!pr pc vs dest out. nc_block pr 0 pc vs dest out`,
  REWRITE_TAC[nc_block; LE; LE_0] THEN SIMP_TAC[nc_run]);;

let NC_BLOCK_ENTER = prove
 (`!pr n pc vs dest out.
    pr pc = (1,0,0,0,SUC pc) /\ nc_block pr n (SUC pc) vs dest out
    ==> nc_block pr (SUC n) pc vs dest out`,
  REWRITE_TAC[nc_block] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  INDUCT_TAC THENL [REWRITE_TAC[nc_run]; ALL_TAC] THEN
  REWRITE_TAC[LE_SUC] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [nc_run] THEN
  ASM_REWRITE_TAC[nc_step; LET_DEF; LET_END_DEF; ARITH; nc_pop] THEN
  DISCH_TAC THEN MATCH_MP_TAC NC_RUN_MORE THEN ASM_MESON_TAC[]);;

let NC_BLOCK_EL = prove
 (`!n h t. EL (SUC n) (CONS (h:cval) t) = EL n t`,
  REWRITE_TAC[EL; TL]);;

let NC_BLOCK_POP = prove
 (`!n h t. nc_pop (SUC n) (CONS h t) = nc_pop n t`,
  REWRITE_TAC[nc_pop; TL]);;

let NC_BLOCK_DROP = prove
 (`!pr bound pc x y vs.
    pr pc = (5,0,0,2,0)
    ==> nc_block pr bound pc (CONS x (CONS y vs)) (SUC pc) (CONS x vs)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NC_BLOCK_START THEN
  ASM_REWRITE_TAC[nc_step; LET_DEF; LET_END_DEF; ARITH; EL; HD; nc_alu;
    prove(`!h h' t. nc_pop 2 (CONS h (CONS h' t)) = t`,
          REWRITE_TAC[ARITH_RULE `2 = SUC(SUC 0)`;nc_pop;TL])]);;
