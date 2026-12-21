needs "../../proof/vm_cons.ml";;

let nc_here = [`ip:num`;`xs:cval list`;`ok:bool`;`n:num`];;
let nc_args = [`read RAX s`;`read RDX s`;`read R8 s`;`read R9 s`];;
let nc_hs = `nc_words (nc_hp stk) s`;;

let NC_PUT_TAC z s =
  MATCH_MP_TAC (SPECL (nc_tsyms @ nc_here @ [z;s]) NC_PUSH_PATH) THEN
  ASM_REWRITE_TAC[nc_vm_stack];;

let NC_VALUE_TAC z =
  REWRITE_TAC[nc_value_out] THEN STRIP_TAC THENL
   [NC_REJECT_TAC; NC_PUT_TAC z `u:x86state`];;

let NC_PICK_PATH_TAC th z =
  let rule = REWRITE_RULE[nc_select] th in
  NC_USE (SPECL [`pc:num`;`stk:int64`;`n:num`;`z:cval`;`read RAX s`;`read RDX s`;nc_hs] rule) "u" THEN
  STRIP_TAC THEN NC_PUT_TAC z `u:x86state`;;

let NC_BUILD_PATH = prove
 (`!pc stk m x program f ip xs ok n z y op imm s.
    4 <= op /\ imm < 4294967296 /\
    nc_next pc stk m x program f ip (CONS (nc_alu op imm z y) xs) ok /\
    nc_env pc stk m x program s /\ nc_vm_stack stk n xs s /\
    read RIP s = word(pc + nc_route op (read RDX s) (read R9 s)) /\
    read RBX s = word f /\ read R13 s = word ip /\ ip < 2 EXP 64 /\
    read RDI s = word op /\ read R10 s = word imm /\
    nc_repr (nc_words (nc_hp stk) s) n z (read RAX s) (read RDX s) /\
    nc_repr (nc_words (nc_hp stk) s) n y (read R8 s) (read R9 s)
    ==> nc_vm_path stk (nc_final pc ok) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nc_vm_stack] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_CASES_TAC `9 <= op` THENL
   [STRIP_TAC THEN
    NC_USE (SPECL ([`pc:num`;`op:num`;`z:cval`;`y:cval`] @ nc_args @
                      [nc_hs;`n:num`;`imm:num`]) NC_SIMPLE_HANDLER) "u" THEN
    NC_VALUE_TAC `nc_alu op imm z y`;
    ALL_TAC] THEN
  SUBGOAL_THEN `op = 4 \/ op = 5 \/ op = 6 \/ op = 7 \/ op = 8` MP_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[nc_route;nc_alu;ARITH] THEN STRIP_TAC THENL
   [NC_USE (SPECL [`pc:num`;`imm:num`;nc_hs;`n:num`] NC_LITERAL) "u" THEN
    NC_VALUE_TAC `Cexp_num imm`;
    NC_PUT_TAC `z:cval` `s:x86state`;
    MATCH_MP_TAC (SPECL (nc_tsyms @ nc_here @ [`z:cval`;`y:cval`;`s:x86state`]) NC_PAIR_PATH) THEN
    ASM_REWRITE_TAC[nc_vm_stack];
    NC_PICK_PATH_TAC NC_FIRST `Cexp_fst z`;
    NC_PICK_PATH_TAC NC_SECOND `Cexp_snd z`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;
