needs "../../proof/vm_exit.ml";;

let NC_MARK_READ = prove
 (`!s stk slots v.
     nc_words (nc_vp stk) s = v /\ 0 < slots /\ slots <= 524288
     ==> read (memory :> bytes64
          (word_add stk (word(1*val(word(32*slots):int64) + 18446744073692774384)))) s =
         v(32*slots-16)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[nc_words;nc_vp] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[MULT_CLAUSES; WORD_ADD; WORD_VAL; WORD_SUB;
    ARITH_RULE `0 < slots ==> 16 <= 32*slots`;
     prove(`word 18446744073692774384:int64 = word_neg(word 16777232)`, CONV_TAC WORD_REDUCE_CONV)] THEN
  CONV_TAC WORD_RULE);;

let NC_RETURN = prove
 (`!pc stk h v n xs x y a b c d.
    nc_frames h v n xs /\ ~(xs = []) /\ LENGTH xs <= 524288 /\ n MOD 32 = 0 /\
    nc_repr h n x a b /\ nc_repr h n y c d ==>
    ensures x86
        (\s. bytes_loaded s (word pc) nc_vm_mc /\ read RIP s = word(pc+0x1ef) /\
             read RSP s = stk /\ read RBP s = word n /\ read R12 s = word (32*LENGTH xs) /\
             read RAX s = a /\ read RDX s = b /\ read R8 s = c /\ read R9 s = d /\
             nc_words (nc_vp stk) s = v)
        (\s. read RIP s = word(pc+0x3cb) \/
             read RIP s = word(pc+0x392) /\ read R13 s = word (nc_address y) /\
             nc_address y < 2 EXP 64 /\
             ?m. read RBP s = word m /\ m <= n /\ m MOD 32 = 0 /\
                 nc_frames h v m xs /\ nc_repr h m x a b)
        (MAYCHANGE [RIP; RBP; R13] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  MP_TAC (SPECL [`s0:x86state`;`stk:int64`;`LENGTH(xs:cval list)`;`v:num->int64`] NC_MARK_READ) THEN
  ASM_REWRITE_TAC[GSYM NOT_LE; LE; LENGTH_EQ_NIL] THEN DISCH_TAC THEN
  NC_VSTEPS 1 2 THEN NC_VBRANCH_TAC THENL [NC_VFINISH;ALL_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0]) THEN
  SUBGOAL_THEN `nc_address y = val(c:int64)` SUBST1_TAC THENL
   [MP_TAC (SPECL [`y:cval`;`h:num->int64`;`n:num`;`c:int64`;`d:int64`] NC_REPR_CASES) THEN
    ASM_REWRITE_TAC[NC_TAG;nc_num;VAL_WORD_0;MULT_CLAUSES;ADD_CLAUSES] THEN
    CONV_TAC WORD_REDUCE_CONV THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[nc_address];
    ALL_TAC] THEN
  NC_VSTEPS 3 5 THEN NC_VBRANCH_TAC THEN NC_CMP_WORDS THENL
   [NC_VFINISH THEN DISJ2_TAC THEN REWRITE_TAC[WORD_VAL; GSYM DIMINDEX_64; VAL_BOUND] THEN
    EXISTS_TAC `n:num` THEN UNDISCH_TAC `nc_repr h n x a b` THEN ASM_REWRITE_TAC[LE_REFL];
    NC_VSTEPS 6 7 THEN NC_VFINISH THEN DISJ2_TAC THEN
    REWRITE_TAC[WORD_VAL; GSYM DIMINDEX_64; VAL_BOUND] THEN
    EXISTS_TAC `val((v:num->int64) (32*LENGTH(xs:cval list)-16))` THEN
    ASM_REWRITE_TAC[WORD_VAL] THEN
    MP_TAC (SPECL [`xs:cval list`;`h:num->int64`;`v:num->int64`;`n:num`;
      `x:cval`;`a:int64`;`b:int64`] NC_REWIND) THEN ASM_REWRITE_TAC[LET_DEF;LET_END_DEF]]);;
