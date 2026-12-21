needs "../../proof/vm_frames.ml";;

let NC_ALLOC_PAIR = prove
 (`!h g n x y a b c d.
    n < 2 EXP 64 /\ nc_same_words n h g /\
    nc_repr h n x a b /\ nc_repr h n y c d /\
    g n = a /\ g (n+8) = b /\ g (n+16) = c /\ g (n+24) = d
    ==> nc_repr g (n+32) (Cexp_pair x y) (word n) nc_pair_tag`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[nc_repr; VAL_WORD; DIMINDEX_64; MOD_LT; LE_REFL] THEN
  CONJ_TAC THEN MATCH_MP_TAC NC_REPR_PREFIX THEN
  MAP_EVERY EXISTS_TAC [`h:num->int64`; `n:num`] THEN ASM_REWRITE_TAC[LE_REFL]);;

let NC_PUSH_SLOT = prove
 (`!h v w n x xs a b.
     n < 2 EXP 64 /\ n MOD 32 = 0 /\
     nc_frames h v n xs /\ nc_repr h n x a b /\
     nc_same_words (32*LENGTH xs) v w /\
     w (32*LENGTH xs) = a /\ w (32*LENGTH xs+8) = b /\ w (32*LENGTH xs+16) = word n
     ==> nc_frames h w n (CONS x xs)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[nc_frames; VAL_WORD; DIMINDEX_64; MOD_LT; LE_REFL] THEN
  MATCH_MP_TAC NC_FRAMES_PREFIX THEN
  MAP_EVERY EXISTS_TAC [`h:num->int64`; `v:num->int64`] THEN
  ASM_REWRITE_TAC[NC_SAME_REFL]);;

let NC_REWIND = prove
 (`!xs h v n x a b.
    nc_frames h v n xs /\ ~(xs = []) /\
    nc_repr h n x a b /\ ~(b = nc_pair_tag)
    ==> let m = val(v(32*LENGTH xs - 16)) in
        m <= n /\ m MOD 32 = 0 /\ nc_frames h v m xs /\ nc_repr h m x a b`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[] THEN POP_ASSUM(K ALL_TAC) THEN
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC cval_INDUCT THEN REWRITE_TAC[nc_repr; LENGTH; LET_DEF; LET_END_DEF;
     ARITH_RULE `32*SUC n - 16 = 32*n+16`] THEN
  MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] NC_FRAME_RELEASE) THEN MESON_TAC[]);;

let NC_GROW_FRAMES = prove
 (`!h g n v xs. nc_frames h v n xs /\ nc_same_words n h g
       ==> nc_frames g v (n+32) xs`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NC_FRAMES_MONO THEN EXISTS_TAC `n:num` THEN
  REWRITE_TAC[LE_ADD] THEN MATCH_MP_TAC NC_FRAMES_PREFIX THEN
  MAP_EVERY EXISTS_TAC [`h:num->int64`; `v:num->int64`] THEN
  ASM_REWRITE_TAC[NC_SAME_REFL]);;
