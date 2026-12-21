needs "../../proof/vm_stores.ml";;

let NC_PUSH = prove
 (`!pc stk off a b n.
    off < 16777216 /\
    nonoverlapping (word pc,987) (word_add (nc_vp stk) (word off),32)
    ==> ensures x86
        (\s. bytes_loaded s (word pc) nc_vm_mc /\ read RIP s = word(pc+0x392) /\
             read RSP s = stk /\ read R12 s = word off /\
             read RAX s = a /\ read RDX s = b /\ read RBP s = word n)
        (\s. read RIP s = word(pc + 0xac) /\ read R12 s = word(off+32) /\
             nc_words (nc_vp stk) s off = a /\ nc_words (nc_vp stk) s (off+8) = b /\
             nc_words (nc_vp stk) s (off+16) = word n)
        (MAYCHANGE [RIP; R12] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
         MAYCHANGE [memory :> bytes(word_add (nc_vp stk) (word off),32)])`,
  REWRITE_TAC[SOME_FLAGS; nc_vp;nc_words] THEN REPEAT STRIP_TAC THEN
  VAL_INT64_TAC `off:num` THEN
  ENSURES_INIT_TAC "s0" THEN NC_VSTEPS 1 2 THEN NC_STORE_STEPS 16777216 3 5 THEN
  NC_VSTEPS 6 7 THEN NC_VFINISH THEN ASM_REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC]);;
