needs "../../proof/vm_decode.ml";;

let NC_LOOP_FETCH fuel =
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[nc_next;nc_vm_stack] THEN MAP_EVERY X_GEN_TAC [`n:num`;`s:x86state`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[nc_env] o
     check (fun th -> fst(strip_comb(concl th)) = `nc_env`)) THEN
  NC_USE (SPECL [`pc:num`;`x:int64`;`m:num`;`ip:num`;fuel;`program:num`] NC_FETCH) "u" THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THENL [NC_REJECT_TAC;ALL_TAC];;

let NC_VM_LOOP = prove
 (`!pc stk m x program fuel. SUC fuel < 2 EXP 64 ==>
    !ip xs ok. (nc_run (nc_fetch program) fuel ip xs ==> ok) ==>
         nc_next pc stk m x program (SUC fuel) ip xs ok`,
  MAP_EVERY X_GEN_TAC [`pc:num`;`stk:int64`;`m:num`;`x:int64`;`program:num`] THEN
  INDUCT_TAC THEN DISCH_TAC THENL
   [NC_LOOP_FETCH `0` THEN ASM_ARITH_TAC;
    NC_LOOP_FETCH `SUC fuel`] THEN
  MP_TAC (ISPEC `nc_decode(val(read R10 u))` (prove
   (`!ins:num#num#num#num#num. ?op i j d imm. ins = (op,i,j,d,imm)`,
    REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[]))) THEN
  MAP_EVERY (fun v -> DISCH_THEN(X_CHOOSE_TAC v) THEN POP_ASSUM MP_TAC)
      [`op:num`;`i:num`;`j:num`;`d:num`;`imm:num`] THEN DISCH_TAC THEN
  MATCH_MP_TAC (SPECL [`pc:num`;`stk:int64`;`m:num`;`x:int64`;`program:num`;`SUC fuel`;
        `ip:num`;`xs:cval list`;`ok:bool`;`n:num`;`u:x86state`;
        `nc_run (nc_fetch program) fuel`;`op:num`;`i:num`;`j:num`;`d:num`;`imm:num`] NC_DECODE_PATH) THEN
  ASM_REWRITE_TAC[nc_vm_stack] THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `SUC fuel < 2 EXP 64` (fun th ->
      REPEAT GEN_TAC THEN FIRST_X_ASSUM (MATCH_ACCEPT_TAC o SPEC_ALL o (fun ih -> MP ih th))) THEN
    ASM_ARITH_TAC;
    UNDISCH_TAC `nc_run (nc_fetch program) (SUC fuel) ip xs ==> ok` THEN
    ASM_REWRITE_TAC[nc_run];
    ASM_ARITH_TAC]);;
