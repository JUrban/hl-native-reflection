needs "../../proof/examples.ml";;

(* Find any set bit. An empty set must not yield a theorem. The second
   length is zero, so R8 holds a convenient literal zero. *)
let nc_search_mc = new_definition
 `nc_search_mc:byte list =
   [word 0xb8; word 1; word 0; word 0; word 0;  // mov eax,1
    word 0x48; word 0x0f; word 0xbc; word 0x11;  // bsf rdx,[rcx]
    word 0x49; word 0x0f; word 0x45; word 0xc0;  // cmovnz rax,r8
    word 0x48; word 0x89; word 0x16; word 0xc3]`;;
let NC_SEARCH_EXEC = X86_MK_EXEC_RULE nc_search_mc;;

let NC_CTZ_BIT = prove
 (`!w:int64. ~(w = word 0) ==>
   val(word (word_ctz w):int64) < 64 /\
   bit (val(word (word_ctz w):int64)) w`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `word_ctz (w:int64) < 64` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM DIMINDEX_64; WORD_CTZ_LT_DIMINDEX]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word (word_ctz (w:int64)):int64) = word_ctz w`
    SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    MP_TAC(ISPECL [`w:int64`; `word_ctz (w:int64)`] WORD_CTZ_UNIQUE_GEN) THEN
    ASM_REWRITE_TAC[DIMINDEX_64] THEN MESON_TAC[]]);;

let NC_SEARCH = prove
 (`nc_computes nc_search_mc 1 0 1 0 T
    (\a b r. r < 64 /\ bit r (word a:int64))`,
  NC_SMALL_TAC NC_SEARCH_EXEC THEN
  X86_SIM_TAC ~preprocess_tac:NC_READ_TAC NC_SEARCH_EXEC (1--5) THEN
  REWRITE_TAC[VAL_EQ_0] THEN COND_CASES_TAC THEN ASM_SIMP_TAC[NC_CTZ_BIT] THEN CONV_TAC WORD_REDUCE_CONV);;
