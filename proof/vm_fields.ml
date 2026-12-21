needs "../../proof/vm_effect.ml";;

let NC_BYTE_EXTEND = prove
 (`!n. n < 256 ==>
    (word_zx (word_zx (word n:byte):int32):int64) = word n /\
    (word_zx (word_shl (word_zx (word_zx (word_zx (word n:byte):int32):int64):int32) 5):int64) =
       word(32*n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ;VAL_WORD_ZX_GEN;VAL_WORD_SHL;VAL_WORD;
                                    DIMINDEX_8;DIMINDEX_32;DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT; ARITH_RULE
   `n < 256 ==> n < 4294967296 /\ n < 18446744073709551616 /\
      32*n < 4294967296 /\ 32*n < 18446744073709551616`]);;

let NC_SLOT_BOUND = prove
 (`!slots i. slots <= 524288 /\ i < 256 ==>
     ((val(word(32*slots):int64) < val(word(32*i):int64) \/
       val(word_sub (word(32*slots)) (word(32*i)):int64) = 0) <=> ~(i < slots)) /\
     (i < slots ==> word_sub (word(32*slots)) (word(32*i)):int64 = word(32*(slots-i)))`,
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[VAL_WORD_SUB_EQ_0;VAL_WORD;DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT; ARITH_RULE `n <= 524288 ==> 32*n < 2 EXP 64`;
                 ARITH_RULE `n < 256 ==> 32*n < 2 EXP 64`] THEN ARITH_TAC;
    ASM_SIMP_TAC[LEFT_SUB_DISTRIB; WORD_SUB; ARITH_RULE `i < s ==> 32*i <= 32*s`]]);;

let NC_FIELDS = prove
 (`!w:int64 op i j d imm. nc_decode (val w) = (op,i,j,d,imm) ==>
    val w MOD 256 = op /\ val(word_ushr w 8) MOD 256 = i /\
    val(word_ushr w 16) MOD 256 = j /\ val(word_ushr w 24) MOD 256 = d /\
    word_ushr w 32 = word imm /\
    op < 256 /\ i < 256 /\ j < 256 /\ d < 256 /\ imm < 4294967296`,
  REWRITE_TAC[nc_decode; PAIR_EQ] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[GSYM VAL_EQ;VAL_WORD_USHR;VAL_WORD;DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC (REWRITE_RULE[DIMINDEX_64] (ISPEC `w:int64` VAL_BOUND)) THEN
  DISCH_TAC THEN SUBGOAL_THEN `val(w:int64) DIV 4294967296 < 4294967296` ASSUME_TAC THENL
   [SIMP_TAC[RDIV_LT_EQ; ARITH] THEN ASM_ARITH_TAC;
    ASM_SIMP_TAC[MOD_LT_EQ; MOD_LT; ARITH;
                 ARITH_RULE `n < 4294967296 ==> n < 18446744073709551616`]]);;
