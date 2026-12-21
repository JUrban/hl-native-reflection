(* Combine classifications from a single HOL session. The variables name
   four lists, with no assumption that the archives are disjoint. *)
needs "../../proof/tame_join.ml";;

let NC_COVER_CASE = prove
 (`!p arch.
    (!g. g IN planeGraphsP p /\ tame g
         ==> ?y. MEM y arch /\ iso_fgraph (fgraph g) y)
    ==> covered (garch arch) p (Seed p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[covered; planeGraphsP_def; IN_ELIM_THM] THEN
  REWRITE_TAC[RTranCl; IN; UNCURRY_DEF; garch] THEN MESON_TAC[]);;

let NC_ALL_TAME = prove
 (`!a b c d:((num list)list)list.
    (!g. g IN planeGraphsP 0 /\ tame g ==> ?y. MEM y a /\ iso_fgraph (fgraph g) y)
    ==> (!g. g IN planeGraphsP 1 /\ tame g ==> ?y. MEM y b /\ iso_fgraph (fgraph g) y)
    ==> (!g. g IN planeGraphsP 2 /\ tame g ==> ?y. MEM y c /\ iso_fgraph (fgraph g) y)
    ==> (!g. g IN planeGraphsP 3 /\ tame g ==> ?y. MEM y d /\ iso_fgraph (fgraph g) y)
    ==> !g. g IN PlaneGraphs /\ tame g
        ==> ?y. MEM y (APPEND a (APPEND b (APPEND c d))) /\ iso_fgraph (fgraph g) y`,
  REPEAT GEN_TAC THEN REPLICATE_TAC 4 DISCH_TAC THEN
  MATCH_MP_TAC (SPECL [`a:((num list)list)list`; `b:((num list)list)list`;
                       `c:((num list)list)list`; `d:((num list)list)list`]
                      CLASSIFICATION4) THEN
  REWRITE_TAC[MEM_APPEND] THEN REPEAT CONJ_TAC THEN
  TRY (MATCH_MP_TAC NC_COVER_CASE THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  MESON_TAC[]);;

let nc_tg_all defs cases =
  if length defs <> 4 || length cases <> 4 then failwith "nc_tg_all: count";
  let rule = SPECL (map (lhand o concl) defs) NC_ALL_TAME in
  let result = rev_itlist (fun th step -> MP step th) cases rule in
  if hyp result <> [] then failwith "nc_tg_all: open";
  result;;
