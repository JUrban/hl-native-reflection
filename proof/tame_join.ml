needs "../../proof/tame_split.ml";;

let nc_group = new_definition
 `nc_group p arch l <=> ALL (\a:xgt7. covered (garch arch) p (FST a)) l`;;

let NC_PART_LEAF = prove
 (`tabprop 18 ==> !p path stk hs fuel arch. p <= 3
   ==> x_checkpart7 path stk (upt 3 (SUC (maxGon p))) F fuel hs arch
   ==> nc_group p arch (x_part7 path stk (upt 3 (SUC (maxGon p))))`,
  REWRITE_TAC[x_checkpart7;LET_DEF;LET_END_DEF;nc_group] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM (fun th -> ACCEPT_TAC (MATCH_MP
   (MATCH_MP (SPECL [`p:num`;`arch:((num list)list)list`] NC_WALK_SOUND)
     (ASSUME `p <= 3`)) th)));;

let NC_PART_BRANCH = prove
 (`tabprop 18 ==> !p path stk. p <= 3
   ==> x_checkpart7 path stk (upt 3 (SUC (maxGon p))) T [] [] []
   ==> !arch. nc_group p arch
          (x_part7 (CONS (0,0) path) stk (upt 3 (SUC (maxGon p))))
       ==> nc_group p arch (x_part7 path stk (upt 3 (SUC (maxGon p))))`,
  REWRITE_TAC[x_checkpart7;LET_DEF;LET_END_DEF;nc_group;x_part7] THEN
  SUBGOAL_THEN `!l:(xgt7)list. x_drop7 l 0 = l` (fun th -> REWRITE_TAC[th]) THENL
   [LIST_INDUCT_TAC THEN REWRITE_TAC[x_drop7];ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC NC_NODE_SPLIT THEN ASM_REWRITE_TAC[]);;

let NC_PART_JOIN = prove
 (`!p arch path stk szs i n.
    ~(n = 0)
    ==> nc_group p arch (x_part7 (CONS (i,n) path) stk szs)
    ==> nc_group p arch (x_part7 (CONS (i+n,0) path) stk szs)
    ==> nc_group p arch (x_part7 (CONS (i,0) path) stk szs)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[nc_group;x_part7;LET_DEF;LET_END_DEF;GSYM NC_DROP_ADD] THEN
  REWRITE_TAC[IMP_IMP;GSYM ALL_APPEND;NC_FIRST_DROP]);;

let NC_GROUP_MONO = prove
 (`!a b. (!y. MEM y a ==> MEM y b)
          ==> !p l. nc_group p a l ==> nc_group p b l`,
  REWRITE_TAC[nc_group;GSYM ALL_MEM] THEN MESON_TAC[COVERED_ARCH_MONO]);;

let NC_CLASSIFY = prove
 (`!p arch. covered (garch arch) p (Seed p)
          ==> !g. g IN planeGraphsP p /\ tame g ==> ?y. MEM y arch /\ iso_fgraph (fgraph g) y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[covered; planeGraphsP_def; IN_ELIM_THM] THEN
  REWRITE_TAC[RTranCl; IN; UNCURRY_DEF; garch] THEN MESON_TAC[]);;
