needs "../../proof/vm_resume.ml";;

let nc_branch = new_definition
 `nc_branch op imm ip z y xs k <=>
    if op = 0 then z = Cexp_num 1 else
    if op = 1 then k imm xs else
    if op = 2 then k (nc_dest z ip imm) xs else
    if op = 3 then k (nc_address y) (CONS z xs) else
    k ip (CONS (nc_alu op imm z y) xs)`;;

let NC_DISPATCH = prove
 (`!pc stk m x program f ip xs ok n z y op imm s k.
    (!q vs. (k q vs ==> ok) ==> nc_next pc stk m x program f q vs ok) /\
    (nc_branch op imm ip z y xs k ==> ok) /\
    imm < 4294967296 /\ ip < 2 EXP 64 /\ ~(xs = []) /\
    nc_env pc stk m x program s /\ nc_vm_stack stk n xs s /\
    read RIP s = word(pc + nc_route op (read RDX s) (read R9 s)) /\
    read RBX s = word f /\ read R13 s = word ip /\
    read RDI s = word op /\ read R10 s = word imm /\
    nc_repr (nc_words (nc_hp stk) s) n z (read RAX s) (read RDX s) /\
    nc_repr (nc_words (nc_hp stk) s) n y (read R8 s) (read R9 s)
    ==> nc_vm_path stk (nc_final pc ok) s`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `4 <= op` THENL
   [STRIP_TAC THEN MATCH_MP_TAC (SPECL (nc_tsyms @ nc_here @
       [`z:cval`;`y:cval`;`op:num`;`imm:num`;`s:x86state`]) NC_BUILD_PATH) THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `nc_branch op imm ip z y xs k ==> ok` THEN
    ASM_SIMP_TAC[nc_branch;ARITH_RULE
     `4 <= op ==> ~(op=0) /\ ~(op=1) /\ ~(op=2) /\ ~(op=3)`];ALL_TAC] THEN
  SUBGOAL_THEN `op = 0 \/ op = 1 \/ op = 2 \/ op = 3` MP_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[nc_branch;nc_route] THEN CONV_TAC (DEPTH_CONV NUM_EQ_CONV) THEN
  REWRITE_TAC[] THEN STRIP_TAC THENL
   [NC_USE (SPECL [`pc:num`;`z:cval`;nc_hs;`n:num`;`read RAX s`;`read RDX s`] NC_HALT) "u" THEN
    STRIP_TAC THENL [NC_REJECT_TAC;MATCH_MP_TAC NC_PATH_NOW THEN ASM_SIMP_TAC[nc_final]];
    MATCH_MP_TAC (SPECL (nc_tsyms @ nc_here @ [`z:cval`;`imm:num`;`s:x86state`]) NC_TRANSFER) THEN
    ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC (SPECL (nc_tsyms @ nc_here @ [`z:cval`;`imm:num`;`s:x86state`]) NC_TRANSFER) THEN
    ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC (SPECL (nc_tsyms @ [`xs:cval list`;`ok:bool`;`n:num`;`z:cval`;`y:cval`;
       `s:x86state`]) NC_RETURN_PATH) THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;
