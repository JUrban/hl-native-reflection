needs "../../proof/vm_stores.ml";;

let NC_PAIR_STORE = prove
 (`!pc stk n a b c d.
    n < 50331584 /\
    nonoverlapping (word pc,987) (word_add (nc_hp stk) (word n),32)
    ==> ensures x86
        (\s. bytes_loaded s (word pc) nc_vm_mc /\ read RIP s = word(pc+0x21c) /\
             read RSP s = stk /\ read RBP s = word n /\
             read RAX s = a /\ read RDX s = b /\ read R8 s = c /\ read R9 s = d)
        (\s. read RIP s = word(pc+0x392) /\ read RBP s = word(n+32) /\
             read RAX s = word n /\ read RDX s = nc_pair_tag /\
             nc_words (nc_hp stk) s n = a /\ nc_words (nc_hp stk) s (n+8) = b /\
             nc_words (nc_hp stk) s (n+16) = c /\ nc_words (nc_hp stk) s (n+24) = d)
        (MAYCHANGE [RIP; RBP; RAX; RDX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
         MAYCHANGE [memory :> bytes(word_add (nc_hp stk) (word n),32)])`,
  REWRITE_TAC[SOME_FLAGS; nc_hp; nc_words] THEN REPEAT STRIP_TAC THEN
  VAL_INT64_TAC `n:num` THEN
  ENSURES_INIT_TAC "s0" THEN NC_VSTEPS 1 2 THEN NC_STORE_STEPS 67108816 3 6 THEN
  NC_VSTEPS 7 10 THEN NC_VFINISH THEN ASM_REWRITE_TAC[NC_TAG; WORD_ADD; WORD_ADD_ASSOC]);;
