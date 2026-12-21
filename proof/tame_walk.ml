(* The step invariant is valid for any advice. Here the next hint is
   offered in a singleton list. A wrong cursor can prevent completion.
   Every graph that reaches the isomorphism test still has to pass it. *)
needs "../../proof/tame_seven.ml";;

let NC_NODE_COVER = nc_table_prove
 (`!p e rest hs arch.
     p <= 3
     ==> let s = x_node7 (CONS e rest) hs (upt 3 (SUC (maxGon p))) arch in
         FST(SND(SND s)) /\
         ALL (\a. covered (garch arch) p (FST a)) (FST s)
         ==> covered (garch arch) p (FST e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC (SPECL [`p:num`;`([e:xgt7],[x_hdh hs],T,0)`;
                 `arch:((num list)list)list`] STEP7_INV) THEN
  ASM_REWRITE_TAC[inv7;x_node7;x_tip7;ALL;LET_DEF;LET_END_DEF] THEN
  MESON_TAC[]);;

let NC_WALK_SOUND = nc_table_prove
 (`!p arch. p <= 3 ==> !fuel stk hs.
     ~(x_walk7 fuel stk hs (upt 3 (SUC (maxGon p))) arch = 0)
     ==> ALL (\a. covered (garch arch) p (FST a)) stk`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[x_walk7];ALL_TAC] THEN
  POP_ASSUM (LABEL_TAC "ih") THEN GEN_TAC THEN GEN_TAC THEN
  MP_TAC (ISPEC `stk:(xgt7)list` list_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
    (X_CHOOSE_THEN `e:xgt7` (X_CHOOSE_THEN `rest:(xgt7)list` SUBST1_TAC))) THEN
  REWRITE_TAC[ALL;x_walk7;x_isnily;x_tly;LET_DEF;LET_END_DEF] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [MP_TAC (SPECL [`p:num`;`e:xgt7`;`rest:(xgt7)list`;
                   `hs:(num#(num)list)list`;`arch:((num list)list)list`]
            NC_NODE_COVER) THEN
    ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN DISCH_THEN MATCH_MP_TAC;
    ALL_TAC] THEN
  USE_THEN "ih" (fun ih -> FIRST_ASSUM (ACCEPT_TAC o MATCH_MP ih)));;

let NC_WALK_COVER = prove
 (`tabprop 18 ==> !p arch fuel tb fs hs.
      p <= 3 /\
      ~(x_walk7 fuel [Seed p,tb,fs] hs (upt 3 (SUC (maxGon p))) arch = 0)
      ==> covered (garch arch) p (Seed p)`,
  DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`p:num`;`arch:((num list)list)list`] NC_WALK_SOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`fuel:num list`;`[Seed p,tb:xtab,fs:num]`;
                             `hs:(num#(num)list)list`]) THEN
  ASM_REWRITE_TAC[ALL]);;
