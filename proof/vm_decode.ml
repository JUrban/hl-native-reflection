needs "../../proof/vm_dispatch.ml";;

let NC_DECODE_PATH = prove
 (`!pc stk m x program f ip xs ok n s k op i j d imm.
    (!q vs. (k q vs ==> ok) ==> nc_next pc stk m x program f q vs ok) /\
    (nc_step (op,i,j,d,imm) k ip xs ==> ok) /\
    SUC ip < 2 EXP 64 /\
    nc_env pc stk m x program s /\ nc_vm_stack stk n xs s /\
    read RIP s = word(pc+0xc5) /\ read RBX s = word f /\ read R13 s = word(SUC ip) /\
    nc_decode(val(read R10 s)) = (op,i,j,d,imm)
    ==> nc_vm_path stk (nc_final pc ok) s`,
  REWRITE_TAC[nc_vm_stack] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP NC_FIELDS) THEN
  NC_USE (SPECL [`pc:num`;`stk:int64`;`LENGTH(xs:cval list)`;`read R10 s`;
             `nc_words (nc_vp stk) s`;`op:num`;`i:num`;`j:num`;`d:num`;`imm:num`] NC_ACCESS) "u" THEN
  STRIP_TAC THENL [NC_REJECT_TAC;ALL_TAC] THEN
  NC_USE (SPECL [`pc:num`;`op:num`;`read RDX u`;`read R9 u`] NC_ROUTE) "t" THEN DISCH_TAC THEN
  MAP_EVERY (fun (ix,th) ->
    MP_TAC (SPECL [ix;`xs:cval list`;nc_hs;`nc_words (nc_vp stk) s`;`n:num`] th) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC])
    [`i:num`,NC_FRAME_LOOKUP; `j:num`,NC_FRAME_LOOKUP; `d:num`,NC_FRAME_POP] THEN
  SUBGOAL_THEN `~(nc_pop d (xs:cval list) = [])` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  MATCH_MP_TAC (SPECL (nc_tsyms @ [`SUC ip`;`nc_pop d (xs:cval list)`;`ok:bool`;`n:num`;
      `EL i (xs:cval list)`;`EL j (xs:cval list)`;`op:num`;`imm:num`;`t:x86state`;
      `k:num->cval list->bool`]) NC_DISPATCH) THEN
  ASM_REWRITE_TAC[nc_vm_stack] THEN REPEAT CONJ_TAC THEN
  TRY (ASM_ARITH_TAC THEN NO_TAC) THEN
  UNDISCH_TAC `nc_step (op,i,j,d,imm) k ip xs ==> ok` THEN
  REWRITE_TAC[nc_step;LET_DEF;LET_END_DEF;nc_branch;nc_dest]);;
