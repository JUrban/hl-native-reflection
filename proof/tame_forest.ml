(* Return a number after each individual subtree. The next sibling
   therefore runs after the VM has released the whole subtree's pairs. *)
needs "../../proof/tame_join.ml";;
needs "../tame/forest7.ml";;

let NC_FOREST_SOUND = nc_table_prove
 (`!p arch. p <= 3 ==> !fuel stk hs.
     ~(x_forest7 fuel stk hs (upt 3 (SUC (maxGon p))) arch = 0)
     ==> ALL (\a. covered (garch arch) p (FST a)) stk`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[x_forest7];ALL_TAC] THEN
  POP_ASSUM (LABEL_TAC "ih") THEN GEN_TAC THEN GEN_TAC THEN
  MP_TAC (ISPEC `stk:(xgt7)list` list_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
    (X_CHOOSE_THEN `e:xgt7` (X_CHOOSE_THEN `rest:(xgt7)list` SUBST1_TAC))) THEN
  REWRITE_TAC[ALL] THEN
  MP_TAC (ISPEC `rest:(xgt7)list` list_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
    (X_CHOOSE_THEN `u:xgt7` (X_CHOOSE_THEN `us:(xgt7)list` SUBST1_TAC))) THENL
   [REWRITE_TAC[ALL;x_forest7;x_isnily;x_tly;LET_DEF;LET_END_DEF] THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN DISCH_TAC THEN
    MP_TAC (SPECL [`p:num`;`e:xgt7`;`[]:(xgt7)list`;
                   `hs:(num#(num)list)list`;`arch:((num list)list)list`]
            NC_NODE_COVER) THEN
    ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "ih" (fun ih -> FIRST_ASSUM (ACCEPT_TAC o MATCH_MP ih));
    REWRITE_TAC[x_forest7;x_isnily;x_tly;x_tip7;LET_DEF;LET_END_DEF] THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN DISCH_TAC THEN
    CONJ_TAC THEN USE_THEN "ih" (fun ih -> FIRST_ASSUM
      (fun th -> let s = MATCH_MP ih th in
                 ACCEPT_TAC s ORELSE ACCEPT_TAC(REWRITE_RULE[ALL] s)))]);;

let NC_FOREST_LEAF = prove
 (`tabprop 18 ==> !p path stk hs fuel arch. p <= 3
   ==> x_checkforest7 path stk (upt 3 (SUC (maxGon p))) F fuel hs arch
   ==> nc_group p arch (x_part7 path stk (upt 3 (SUC (maxGon p))))`,
  REWRITE_TAC[x_checkforest7;LET_DEF;LET_END_DEF;nc_group] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM (fun th -> ACCEPT_TAC (MATCH_MP
   (MATCH_MP (SPECL [`p:num`;`arch:((num list)list)list`] NC_FOREST_SOUND)
     (ASSUME `p <= 3`)) th)));;

let NC_FOREST_BRANCH = prove
 (`tabprop 18 ==> !p path stk. p <= 3
   ==> x_checkforest7 path stk (upt 3 (SUC (maxGon p))) T [] [] []
   ==> !arch. nc_group p arch
          (x_part7 (CONS (0,0) path) stk (upt 3 (SUC (maxGon p))))
       ==> nc_group p arch (x_part7 path stk (upt 3 (SUC (maxGon p))))`,
  REWRITE_TAC[x_checkforest7;LET_DEF;LET_END_DEF;nc_group;x_part7] THEN
  SUBGOAL_THEN `!l:(xgt7)list. x_drop7 l 0 = l` (fun th -> REWRITE_TAC[th]) THENL
   [LIST_INDUCT_TAC THEN REWRITE_TAC[x_drop7];ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC NC_NODE_SPLIT THEN ASM_REWRITE_TAC[]);;
