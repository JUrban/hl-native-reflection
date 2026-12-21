needs "../../proof/vm_build.ml";;

let NC_RETURN_PATH = prove
 (`!pc stk m x program f xs ok n z y s.
    nc_next pc stk m x program f (nc_address y) (CONS z xs) ok /\
    nc_env pc stk m x program s /\ nc_vm_stack stk n xs s /\ ~(xs = []) /\
    read RIP s = word(pc+0x1ef) /\ read RBX s = word f /\
    nc_repr (nc_words (nc_hp stk) s) n z (read RAX s) (read RDX s) /\
    nc_repr (nc_words (nc_hp stk) s) n y (read R8 s) (read R9 s)
    ==> nc_vm_path stk (nc_final pc ok) s`,
  REWRITE_TAC[nc_vm_stack] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  NC_USE (SPECL ([`pc:num`;`stk:int64`;nc_hs;`nc_words (nc_vp stk) s`;`n:num`;
      `xs:cval list`;`z:cval`;`y:cval`] @ nc_args) NC_RETURN) "u" THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `r:num` STRIP_ASSUME_TAC))))) THENL
   [NC_REJECT_TAC;ALL_TAC] THEN
  MATCH_MP_TAC (SPECL (nc_tsyms @ [`nc_address y`;`xs:cval list`;`ok:bool`;`r:num`;
       `z:cval`;`u:x86state`]) NC_PUSH_PATH) THEN
  ASM_REWRITE_TAC[nc_vm_stack] THEN ASM_ARITH_TAC);;

let nc_dest = new_definition
 `nc_dest z ip imm =
    if Cexp_if z (Cexp_num 1) (Cexp_num 0) = Cexp_num 1 then ip else imm`;;

let NC_TRANSFER = prove
 (`!pc stk m x program f ip xs ok n z imm s.
    ip < 2 EXP 64 /\ imm < 4294967296 /\
    nc_env pc stk m x program s /\ nc_vm_stack stk n xs s /\
    read RBX s = word f /\ read R13 s = word ip /\ read R10 s = word imm /\
    nc_repr (nc_words (nc_hp stk) s) n z (read RAX s) (read RDX s) /\
    (read RIP s = word(pc+0x1e7) /\ nc_next pc stk m x program f imm xs ok \/
     read RIP s = word(pc+0x1d8) /\ nc_next pc stk m x program f (nc_dest z ip imm) xs ok)
    ==> nc_vm_path stk (nc_final pc ok) s`,
  REWRITE_TAC[nc_vm_stack;nc_dest] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [NC_HOP (SPECL [`pc:num`;`imm:num`] NC_JUMP) "u";
    NC_USE (SPECL [`pc:num`;`imm:num`;`ip:num`;nc_hs;`n:num`;`z:cval`;`read RAX s`;
                    `read RDX s`] NC_COND) "u"] THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MATCH_MP_TAC o SPECL [`n:num`;`u:x86state`] o REWRITE_RULE[nc_next]) THEN
  ASM_REWRITE_TAC[nc_vm_stack] THEN TRY COND_CASES_TAC THEN ASM_ARITH_TAC);;
