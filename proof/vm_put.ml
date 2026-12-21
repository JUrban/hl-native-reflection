needs "../../proof/vm_hop.ml";;

let nc_vm_stack = new_definition
 `nc_vm_stack stk n xs s <=>
    read RBP s = word n /\ read R12 s = word (32*LENGTH xs) /\
    n <= 50331584 /\ n MOD 32 = 0 /\ LENGTH xs <= 524288 /\
    nc_frames (nc_words (nc_hp stk) s) (nc_words (nc_vp stk) s) n xs`;;

(* The continuation at the top of the interpreter loop allows any
   representation of the retained values and any valid heap frontier. *)
let nc_next = new_definition
 `nc_next pc stk m x program f ip xs ok <=>
    !n s. nc_env pc stk m x program s /\ nc_vm_stack stk n xs s /\
          read RIP s = word(pc+0xac) /\ read RBX s = word f /\
          read R13 s = word ip /\ ip < 2 EXP 64
          ==> nc_vm_path stk (nc_final pc ok) s`;;

let NC_REJECT_TAC =
  MATCH_MP_TAC NC_REJECT THEN
  MAP_EVERY EXISTS_TAC [`m:num`;`x:int64`;`program:num`] THEN ASM_REWRITE_TAC[];;

let NC_PUSH_PATH = prove
 (`!pc stk m x program f ip xs ok n z s.
    nc_next pc stk m x program f ip (CONS z xs) ok /\
    nc_env pc stk m x program s /\ nc_vm_stack stk n xs s /\
    read RIP s = word(pc+0x392) /\ read RBX s = word f /\
    read R13 s = word ip /\ ip < 2 EXP 64 /\
    nc_repr (nc_words (nc_hp stk) s) n z (read RAX s) (read RDX s)
    ==> nc_vm_path stk (nc_final pc ok) s`,
  REWRITE_TAC[nc_vm_stack] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `32 * LENGTH(xs:cval list) = 16777216` THENL
   [NC_HOP (SPEC `pc:num` NC_STACK_FULL) "u" THEN DISCH_TAC THEN NC_REJECT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `32 * LENGTH(xs:cval list) + 32 <= 16777216` ASSUME_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ARITH_RULE `32*n = 16777216 <=> n = 524288`]) THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC (SPECL [`pc:num`;`stk:int64`;`32 * LENGTH(xs:cval list)`;`read RAX s`;
                 `read RDX s`;`n:num`] NC_PUSH) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[nc_env] o check (fun th -> fst(strip_comb(concl th)) = `nc_env`)) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[nc_hp]) THEN REWRITE_TAC[nc_vp] THEN NONOVERLAPPING_TAC;
    DISCH_THEN (fun th -> NC_HOP th "u") THEN STRIP_TAC] THEN
  FIRST_ASSUM (MP_TAC o MATCH_MP NC_PUSH_KEEP) THEN DISCH_TAC THEN
  FIRST_X_ASSUM (MATCH_MP_TAC o SPECL [`n:num`;`u:x86state`] o REWRITE_RULE[nc_next]) THEN
  ASM_REWRITE_TAC[nc_vm_stack; LENGTH; ARITH_RULE `32*SUC n = 32*n+32`] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NC_PUSH_EFFECT THEN
  MAP_EVERY EXISTS_TAC [`s:x86state`;`read RAX s`;`read RDX s`;`32 * LENGTH(xs:cval list)`] THEN
  ASM_REWRITE_TAC[]);;
