(* The abstract stack and immutable pair arena. Offsets and capacities are
   in bytes. A slot contains a value and the heap size at the time it was
   pushed. Returning a number may discard everything above the last retained
   slot's mark. The argument includes older pointers reachable via pairs. *)
needs "../../proof/vm.ml";;

let nc_pair_tag = new_definition
 `nc_pair_tag:int64 = word_not (word 0)`;;

let nc_repr = define
 `(nc_repr (h:num->int64) bound (Cexp_num n) (lo:int64) (hi:int64) <=>
     ~(hi = nc_pair_tag) /\ n = val lo + 2 EXP 64 * val hi) /\
  (nc_repr h bound (Cexp_pair x y) lo hi <=>
     hi = nc_pair_tag /\ val lo + 32 <= bound /\
     nc_repr h (val lo) x (h (val lo)) (h (val lo + 8)) /\
     nc_repr h (val lo) y (h (val lo + 16)) (h (val lo + 24)))`;;

let nc_frames = define
 `(nc_frames h (v:num->int64) peak [] <=> T) /\
  (nc_frames h v peak (CONS x xs) <=>
    val(v(32 * LENGTH xs + 16)) <= peak /\
    val(v(32 * LENGTH xs + 16)) MOD 32 = 0 /\
    nc_repr h (val(v(32 * LENGTH xs + 16))) x
              (v(32 * LENGTH xs)) (v(32 * LENGTH xs + 8)) /\
    nc_frames h v (val(v(32 * LENGTH xs + 16))) xs)`;;

let nc_same_words = new_definition
 `nc_same_words n (h:num->int64) g <=> !i. i + 8 <= n ==> g i = h i`;;

let NC_SAME_REFL = prove
 (`!n h. nc_same_words n h h`,
  REWRITE_TAC[nc_same_words]);;

let NC_SAME_DOWN = prove
 (`!n m h g. nc_same_words n h g /\ m <= n ==> nc_same_words m h g`,
  REWRITE_TAC[nc_same_words] THEN MESON_TAC[LE_TRANS]);;

let NC_REPR_PREFIX = prove
 (`!x h g n m a b. nc_repr h n x a b /\ nc_same_words n h g /\ n <= m
                    ==> nc_repr g m x a b`,
  MATCH_MP_TAC cval_INDUCT THEN REWRITE_TAC[nc_repr] THEN
  CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(g:num->int64) (val (a:int64)) = h (val a) /\
    g (val a+8) = h (val a+8) /\
    g (val a+16) = h (val a+16) /\
    g (val a+24) = h (val a+24)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM (fun th -> ASSUME_TAC (REWRITE_RULE[nc_same_words]
       (check (fun t -> is_const (fst(strip_comb(concl t))) &&
                         fst(strip_comb(concl t)) = `nc_same_words`) th))) THEN
    REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `h:num->int64` THEN
    EXISTS_TAC `val(a:int64)` THEN ASM_REWRITE_TAC[LE_REFL] THEN
    MATCH_MP_TAC NC_SAME_DOWN THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;
