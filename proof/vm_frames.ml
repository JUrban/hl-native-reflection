needs "../../proof/vm_heap.ml";;

let NC_REPR_MONO = prove
 (`!h n m x a b. nc_repr h n x a b /\ n <= m ==> nc_repr h m x a b`,
  MESON_TAC[NC_REPR_PREFIX; NC_SAME_REFL]);;

let NC_FRAMES_MONO = prove
 (`!xs h v n m. nc_frames h v n xs /\ n <= m ==> nc_frames h v m xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[nc_frames] THEN MESON_TAC[LE_TRANS]);;

let NC_FRAMES_PREFIX = prove
 (`!xs h g v w n.
     nc_frames h v n xs /\ nc_same_words n h g /\
     nc_same_words (32 * LENGTH xs) v w
     ==> nc_frames g w n xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[nc_frames; LENGTH] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(w:num->int64) (32*LENGTH(t:cval list)) = v(32*LENGTH t) /\
    w (32*LENGTH t+8) = v(32*LENGTH t+8) /\
    w (32*LENGTH t+16) = v(32*LENGTH t+16)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `nc_same_words (32 * SUC(LENGTH(t:cval list))) v w` THEN
    REWRITE_TAC[nc_same_words] THEN DISCH_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NC_REPR_PREFIX THEN
    MAP_EVERY EXISTS_TAC [`h':num->int64`;`val((v:num->int64) (32*LENGTH(t:cval list)+16))`] THEN
    ASM_REWRITE_TAC[LE_REFL] THEN MATCH_MP_TAC NC_SAME_DOWN THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`h':num->int64`;`v:num->int64`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC NC_SAME_DOWN THENL
     [EXISTS_TAC `n:num`; EXISTS_TAC `32*SUC(LENGTH(t:cval list))`] THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

let NC_FRAME_LOOKUP = prove
 (`!i xs h v n.
     nc_frames h v n xs /\ i < LENGTH xs
     ==> nc_repr h n (EL i xs)
           (v(32 * (LENGTH xs - 1 - i))) (v(32 * (LENGTH xs - 1 - i) + 8))`,
  INDUCT_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[nc_frames; LENGTH; EL; HD; TL; CONJUNCT1 LT; LT_SUC; LT_0; SUB_0;
              ARITH_RULE `SUC n - 1 = n`; ARITH_RULE `n - SUC m = n - 1 - m`] THEN
  ASM_MESON_TAC[NC_REPR_MONO]);;

let NC_FRAME_POP = prove
 (`!d xs h v n. nc_frames h v n xs /\ d < LENGTH xs ==>
      nc_frames h v n (nc_pop d xs) /\
      LENGTH(nc_pop d xs) = LENGTH xs - d`,
  INDUCT_TAC THENL [REWRITE_TAC[nc_pop; SUB_0] THEN MESON_TAC[]; ALL_TAC] THEN
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[nc_frames; LENGTH; nc_pop; TL; CONJUNCT1 LT; LT_SUC; SUB_SUC] THEN
  ASM_MESON_TAC[NC_FRAMES_MONO]);;

let NC_FRAME_RELEASE = prove
 (`!x xs h v n.
    nc_frames h v n (CONS x xs)
    ==> let m = val(v(32 * LENGTH xs + 16)) in
        m <= n /\ m MOD 32 = 0 /\ nc_frames h v m (CONS x xs)`,
  REWRITE_TAC[nc_frames; LET_DEF; LET_END_DEF; LE_REFL] THEN MESON_TAC[]);;
