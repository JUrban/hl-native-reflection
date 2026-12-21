needs "../../proof/vm_ingest.ml";;

let NC_INPUT_REPR = prove
 (`!h g n a b ts.
    n + 64 <= 16777216 /\ nc_same_words n h g /\ nc_repr h n ts a b /\
    g (n+8) = word 0 /\ g (n+24) = word 0 /\ g (n+32) = word n /\
    g (n+40) = nc_pair_tag /\ g (n+48) = a /\ g (n+56) = b
    ==> ?us. nc_repr g (n+64) us (word(n+32)) nc_pair_tag`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `Cexp_pair
     (Cexp_pair (Cexp_num(val((g:num->int64) n))) (Cexp_num(val(g (n+16))))) ts` THEN
  ASM_SIMP_TAC[nc_repr; VAL_WORD; DIMINDEX_64; MOD_LT;
    ARITH_RULE `n+64 <= 16777216 ==> n < 2 EXP 64 /\ n+32 < 2 EXP 64`;
    GSYM ADD_ASSOC; ADD_CLAUSES; MULT_CLAUSES; LE_REFL; VAL_WORD_0] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[LE_REFL;NC_TAG;VAL_WORD_0;
    MULT_CLAUSES;ADD_CLAUSES] THEN CONV_TAC WORD_REDUCE_CONV THEN
  MATCH_MP_TAC NC_REPR_PREFIX THEN MAP_EVERY EXISTS_TAC [`h:num->int64`;`n:num`] THEN
  ASM_REWRITE_TAC[LE_ADD]);;

let NC_INPUT_EFFECT = prove
 (`!stk n s t ts.
    n + 64 <= 16777216 /\
    nc_repr (nc_words (nc_hp stk) s) n ts (read RAX s) (read RDX s) /\
    nc_unchanged (word_add (nc_hp stk) (word n)) 64 s t /\
    nc_words (nc_hp stk) t (n+8) = word 0 /\
    nc_words (nc_hp stk) t (n+24) = word 0 /\
    nc_words (nc_hp stk) t (n+32) = word n /\
    nc_words (nc_hp stk) t (n+40) = nc_pair_tag /\
    nc_words (nc_hp stk) t (n+48) = read RAX s /\
    nc_words (nc_hp stk) t (n+56) = read RDX s
    ==> ?us. nc_repr (nc_words (nc_hp stk) t) (n+64) us (word(n+32)) nc_pair_tag`,
  REWRITE_TAC[nc_unchanged] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC NC_INPUT_REPR THEN
  MAP_EVERY EXISTS_TAC [nc_hs;`read RAX s`;`read RDX s`;`ts:cval`] THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[nc_hp] THEN NONOVERLAPPING_TAC);;
