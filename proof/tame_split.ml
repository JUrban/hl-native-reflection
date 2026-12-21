needs "../../proof/tame_parts.ml";;

let NC_EMPTY_NODE = prove
 (`!e es szs arch.
    FST(SND(SND(x_node7 (CONS e es) [] szs [])))
    ==> x_node7 (CONS e es) [] szs arch = x_node7 (CONS e es) [] szs []`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x_node7;x_tip7;x_step7;x_isnily;
    x_hdy;x_tly;x_step7b;x_step7c;LET_DEF;LET_END_DEF;x_findiso] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]));;

let NC_NODE_SPLIT = nc_table_prove
 (`!p arch l. p <= 3 /\
    x_isnily (x_tly l) /\
    FST(SND(SND(x_node7 l [] (upt 3 (SUC (maxGon p))) [])))
    ==> ALL (\a. covered (garch arch) p (FST a)) (x_kids7 l (upt 3 (SUC (maxGon p))))
    ==> ALL (\a. covered (garch arch) p (FST a)) l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  REWRITE_TAC[x_tly] THEN
  MP_TAC(ISPEC `t:(xgt7)list` list_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
    (X_CHOOSE_THEN `e:xgt7` (X_CHOOSE_THEN `es:(xgt7)list` SUBST1_TAC))) THEN
  REWRITE_TAC[ALL;x_isnily] THEN STRIP_TAC THEN
  MP_TAC (SPECL [`p:num`;`h:xgt7`;`[]:(xgt7)list`;
               `[]:(num#(num)list)list`;`arch:((num list)list)list`] NC_NODE_COVER) THEN
  FIRST_ASSUM(fun th -> let eq = MATCH_MP NC_EMPTY_NODE th in
                         SUBST1_TAC (SPEC `arch:((num list)list)list` eq)) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;x_kids7]);;
