needs "../../proof/vm_put.ml";;

let NC_HEAP_ROOM = prove
 (`!n. n <= 50331584 /\ n MOD 32 = 0 /\ ~(n = 50331584) ==>
       n + 32 <= 50331584 /\ (n+32) MOD 32 = 0`,
  GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ALL_TAC; ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV] THEN
  MP_TAC (SPECL [`n:num`;`32`] DIVISION) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  SUBGOAL_THEN `~(n DIV 32 = 1572862)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(n = 50331584)` THEN
    MP_TAC (SPECL [`n:num`;`32`] DIVISION) THEN ASM_REWRITE_TAC[ARITH] THEN ARITH_TAC;
    ALL_TAC] THEN SIMP_TAC[MOD_ADD_MOD; ARITH] THEN ASM_ARITH_TAC);;

let nc_tsyms = [`pc:num`;`stk:int64`;`m:num`;`x:int64`;`program:num`;`f:num`];;

let NC_PAIR_PATH = prove
 (`!pc stk m x program f ip xs ok n z y s.
    nc_next pc stk m x program f ip (CONS (Cexp_pair z y) xs) ok /\
    nc_env pc stk m x program s /\ nc_vm_stack stk n xs s /\
    read RIP s = word(pc+0x21c) /\ read RBX s = word f /\
    read R13 s = word ip /\ ip < 2 EXP 64 /\
    nc_repr (nc_words (nc_hp stk) s) n z (read RAX s) (read RDX s) /\
    nc_repr (nc_words (nc_hp stk) s) n y (read R8 s) (read R9 s)
    ==> nc_vm_path stk (nc_final pc ok) s`,
  REWRITE_TAC[nc_vm_stack] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `n = 50331584` THENL
   [NC_HOP (SPEC `pc:num` NC_HEAP_FULL) "u" THEN DISCH_TAC THEN NC_REJECT_TAC;
    ALL_TAC] THEN
  MP_TAC (SPEC `n:num` NC_HEAP_ROOM) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC (SPECL [`pc:num`;`stk:int64`;`n:num`;`read RAX s`;
                 `read RDX s`;`read R8 s`;`read R9 s`] NC_PAIR_STORE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[nc_env] o check (fun th -> fst(strip_comb(concl th)) = `nc_env`)) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[nc_hp]) THEN REWRITE_TAC[nc_hp] THEN NONOVERLAPPING_TAC;
    DISCH_THEN (fun th -> NC_HOP th "u") THEN STRIP_TAC] THEN
  FIRST_ASSUM (MP_TAC o MATCH_MP NC_PAIR_KEEP) THEN DISCH_TAC THEN
  MP_TAC (SPECL [`stk:int64`;`s:x86state`;`u:x86state`;`n:num`;`xs:cval list`;
        `z:cval`;`y:cval`;`read RAX s`;`read RDX s`;`read R8 s`;`read R9 s`] NC_PAIR_EFFECT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;STRIP_TAC] THEN
  MATCH_MP_TAC (SPECL (nc_tsyms @ [`ip:num`;`xs:cval list`;`ok:bool`;`n+32`;`Cexp_pair z y`;
     `u:x86state`]) NC_PUSH_PATH) THEN ASM_REWRITE_TAC[nc_vm_stack]);;
