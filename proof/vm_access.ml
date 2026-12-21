needs "../../proof/vm_fields.ml";;

let NC_SLOT_READ_TAC index off =
  let k = mk_small_numeral (32 - off) in
  let addr = mk_numeral (pow2 64 -/ Num.num_of_int (16777248 - off)) in
  let neg = prove(subst [addr,`u:num`;mk_small_numeral(16777248-off),`w:num`]
     `word u:int64 = word_neg(word w)`, CONV_TAC WORD_REDUCE_CONV) in
  let slot = subst [index,`i:num`;k,`k:num`]
      `val(word_sub (word(32*(slots-i))) (word k):int64)` in
  SUBGOAL_THEN (subst [addr,`u:num`;index,`i:num`;slot,`idx:num`]
    `read (memory :> bytes64 (word_add stk (word (1 * val(word(32*(slots-i)):int64) + u)))) s0 =
     (v:num->int64) idx`) ASSUME_TAC THENL
   [MP_TAC (AP_THM (ASSUME `nc_words (nc_vp stk) s0 = v`) slot) THEN
    REWRITE_TAC[nc_words;nc_vp] THEN
    MATCH_MP_TAC (MESON[] `x = y ==> y = z ==> x = z`) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[neg; WORD_ADD;WORD_VAL; MULT_CLAUSES] THEN CONV_TAC WORD_RULE;
    ALL_TAC];;

let NC_SLOT_INDEX = prove
 (`!slots i. slots <= 524288 /\ i < slots ==>
   val(word_sub (word(32*(slots-i))) (word 32):int64) = 32*(slots-1-i) /\
   val(word_sub (word(32*(slots-i))) (word 24):int64) = 32*(slots-1-i)+8`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES;VAL_WORD;DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `s <= 524288 ==> 32*(s-i) < 18446744073709551616`] THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

let NC_NORMALIZE_SLOT =
  W(fun (asl,_) ->
    let machine th = exists (fun x -> type_of x = `:x86state`) (frees(concl th)) in
    let sim = SIMP_RULE (filter (not o machine) (map snd asl) @
                    [NC_BYTE_EXTEND; NC_SLOT_BOUND; WORD_USHR_COMPOSE; ARITH]) in
    RULE_ASSUM_TAC (fun th -> if machine th then sim th else th));;

let NC_CHECK_SLOT =
  NC_NORMALIZE_SLOT THEN NC_VBRANCH_TAC THENL [NC_VFINISH; NC_NORMALIZE_SLOT];;
let NC_ACCESS = prove
 (`!pc stk slots w v op i j d imm.
    slots <= 524288 /\ nc_decode (val w) = (op,i,j,d,imm)
    ==> ensures x86
        (\s. bytes_loaded s (word pc) nc_vm_mc /\ read RIP s = word(pc+0xc5) /\
             read RSP s = stk /\ read R12 s = word (32*slots) /\
             read R10 s = w /\ nc_words (nc_vp stk) s = v)
        (\s. read RIP s = word(pc+0x3cb) \/
             read RIP s = word(pc+0x12f) /\ read RDI s = word op /\ read R10 s = word imm /\
             i < slots /\ j < slots /\ d < slots /\
             read RAX s = v(32*(slots-1-i)) /\ read RDX s = v(32*(slots-1-i)+8) /\
             read R8 s = v(32*(slots-1-j)) /\ read R9 s = v(32*(slots-1-j)+8) /\
             read R12 s = word (32*(slots-d)))
        (MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R12] ,,
         MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP NC_FIELDS) THEN
  ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun ix -> NC_SLOT_READ_TAC ix 0 THEN NC_SLOT_READ_TAC ix 8) [`i:num`;`j:num`] THEN
  NC_VSTEPS 1 7 THEN NC_CHECK_SLOT THEN
  NC_VSTEPS 8 15 THEN NC_CHECK_SLOT THEN
  NC_VSTEPS 16 22 THEN NC_CHECK_SLOT THEN
  NC_VSTEPS 23 23 THEN NC_NORMALIZE_SLOT THEN NC_VFINISH THEN
  ASM_SIMP_TAC[NC_SLOT_INDEX]);;
