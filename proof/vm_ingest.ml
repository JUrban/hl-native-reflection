needs "../../proof/vm_loop.ml";;

(* The checker may accept any witness. Each low half is a number by
   construction, so only its high half has to be identified here. *)
let NC_INPUT_STEP = prove
 (`!pc stk n left a b.
    n + 64 <= 16777216 /\ left < 262144 /\
    nonoverlapping (word pc,987) (word_add (nc_hp stk) (word n),64)
    ==> ensures x86
        (\s. bytes_loaded s (word pc) nc_vm_mc /\ read RIP s = word(pc+0x2b) /\
             read RSP s = stk /\ read RBP s = word n /\ read R8 s = word(SUC left) /\
             read RAX s = a /\ read RDX s = b)
        (\s. read RIP s = word(pc+(if left = 0 then 0x9a else 0x2b)) /\
             read RBP s = word(n+64) /\ read R8 s = word left /\
             read RAX s = word(n+32) /\ read RDX s = nc_pair_tag /\
             nc_words (nc_hp stk) s (n+8) = word 0 /\
             nc_words (nc_hp stk) s (n+24) = word 0 /\
             nc_words (nc_hp stk) s (n+32) = word n /\
             nc_words (nc_hp stk) s (n+40) = nc_pair_tag /\
             nc_words (nc_hp stk) s (n+48) = a /\
             nc_words (nc_hp stk) s (n+56) = b)
        (MAYCHANGE [RIP; RBP; RAX; RDX; R8; R9; RCX; RSI] ,,
         MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
         MAYCHANGE [memory :> bytes(word_add (nc_hp stk) (word n),64)])`,
  REWRITE_TAC[SOME_FLAGS; nc_hp; nc_words] THEN REPEAT STRIP_TAC THEN
  VAL_INT64_TAC `n:num` THEN
  ENSURES_INIT_TAC "s0" THEN NC_VSTEPS 1 4 THEN NC_STORE_STEPS 67108816 5 12 THEN
  NC_VSTEPS 13 18 THEN NC_VFINISH THEN
  ASM_REWRITE_TAC[NC_TAG; WORD_ADD; WORD_ADD_ASSOC;
     WORD_RULE `word_sub (word(SUC n)) (word 1):int64 = word n`] THEN
  VAL_INT64_TAC `left:num` THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let NC_INPUT_KEEP = nc_memory_frame NC_INPUT_STEP;;
