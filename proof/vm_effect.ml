needs "../../proof/vm_preserve.ml";;

let NC_VS_DISJOINT = prove
 (`!stk n off. n <= 50331584 /\ off + 32 <= 16777216 ==>
    nonoverlapping (nc_hp stk,n) (word_add (nc_vp stk) (word off),32) /\
    nonoverlapping (nc_vp stk,off) (word_add (nc_vp stk) (word off),32)`,
  REWRITE_TAC[nc_hp; nc_vp] THEN REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;

let NC_HP_DISJOINT = prove
 (`!stk n off. n + 32 <= 50331584 /\ off <= 16777216 ==>
    nonoverlapping (nc_hp stk,n) (word_add (nc_hp stk) (word n),32) /\
    nonoverlapping (nc_vp stk,off) (word_add (nc_hp stk) (word n),32)`,
  REWRITE_TAC[nc_hp; nc_vp] THEN REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;

let NC_PUSH_EFFECT = prove
 (`!stk s t n xs x a b off.
    off = 32 * LENGTH xs /\ n <= 50331584 /\ n MOD 32 = 0 /\ off + 32 <= 16777216 /\
    nc_frames (nc_words (nc_hp stk) s) (nc_words (nc_vp stk) s) n xs /\
    nc_repr (nc_words (nc_hp stk) s) n x a b /\
    nc_unchanged (word_add (nc_vp stk) (word off)) 32 s t /\
    nc_words (nc_vp stk) t off = a /\ nc_words (nc_vp stk) t (off+8) = b /\
    nc_words (nc_vp stk) t (off+16) = word n
    ==> nc_frames (nc_words (nc_hp stk) t) (nc_words (nc_vp stk) t) n (CONS x xs)`,
  REWRITE_TAC[nc_unchanged] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_THEN `off = 32 * LENGTH(xs:cval list)` SUBST_ALL_TAC THEN
  MP_TAC (SPECL [`stk:int64`;`n:num`;`32 * LENGTH(xs:cval list)`] NC_VS_DISJOINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NC_PUSH_SLOT THEN
  MAP_EVERY EXISTS_TAC [`nc_words (nc_vp stk) s`;`a:int64`;`b:int64`] THEN
  ASM_SIMP_TAC[NC_VS_DISJOINT] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NC_FRAMES_PREFIX THEN
    MAP_EVERY EXISTS_TAC [`nc_words (nc_hp stk) s`;`nc_words (nc_vp stk) s`];
    MATCH_MP_TAC NC_REPR_PREFIX THEN
    MAP_EVERY EXISTS_TAC [`nc_words (nc_hp stk) s`;`n:num`]] THEN
  ASM_SIMP_TAC[NC_VS_DISJOINT; LE_REFL; NC_SAME_REFL]);;

let NC_PAIR_EFFECT = prove
 (`!stk s t n xs x y a b c d.
    n + 32 <= 50331584 /\ 32 * LENGTH xs <= 16777216 /\
    nc_frames (nc_words (nc_hp stk) s) (nc_words (nc_vp stk) s) n xs /\
    nc_repr (nc_words (nc_hp stk) s) n x a b /\
    nc_repr (nc_words (nc_hp stk) s) n y c d /\
    nc_unchanged (word_add (nc_hp stk) (word n)) 32 s t /\
    nc_words (nc_hp stk) t n = a /\ nc_words (nc_hp stk) t (n+8) = b /\
    nc_words (nc_hp stk) t (n+16) = c /\ nc_words (nc_hp stk) t (n+24) = d
    ==> nc_frames (nc_words (nc_hp stk) t) (nc_words (nc_vp stk) t) (n+32) xs /\
        nc_repr (nc_words (nc_hp stk) t) (n+32) (Cexp_pair x y) (word n) nc_pair_tag`,
  REWRITE_TAC[nc_unchanged] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`stk:int64`;`n:num`;`32 * LENGTH(xs:cval list)`] NC_HP_DISJOINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC NC_FRAMES_MONO THEN EXISTS_TAC `n:num` THEN REWRITE_TAC[LE_ADD] THEN
    MATCH_MP_TAC NC_FRAMES_PREFIX THEN
    MAP_EVERY EXISTS_TAC [`nc_words (nc_hp stk) s`;`nc_words (nc_vp stk) s`] THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC NC_ALLOC_PAIR THEN
    MAP_EVERY EXISTS_TAC [`nc_words (nc_hp stk) s`;`a:int64`;`b:int64`;`c:int64`;`d:int64`] THEN
    ASM_SIMP_TAC[] THEN ASM_ARITH_TAC]);;
