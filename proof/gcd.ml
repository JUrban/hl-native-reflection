(* Euclid by subtraction, for one 64-bit limb per operand. *)
needs "../../proof/examples.ml";;

let nc_gcd_mc = define_word_list "nc_gcd_mc" (term_of_array [|
  0x48;0x8b;0x01;       (*  0 mov rax,[rcx] *)
  0x49;0x8b;0x11;       (*  3 mov rdx,[r9] *)
  0x48;0x85;0xc0;       (*  6 test rax,rax *)
  0x74;0x18;            (*  9 jz 35 *)
  0x48;0x85;0xd2;       (* 11 test rdx,rdx *)
  0x74;0x13;            (* 14 jz 35 *)
  0x48;0x39;0xd0;       (* 16 cmp rax,rdx *)
  0x48;0x89;0xc1;       (* 19 mov rcx,rax *)
  0x48;0x0f;0x42;0xc2;  (* 22 cmovb rax,rdx *)
  0x48;0x0f;0x42;0xd1;  (* 26 cmovb rdx,rcx *)
  0x48;0x29;0xd0;       (* 30 sub rax,rdx *)
  0xeb;0xe3;            (* 33 jmp 6 *)
  0x48;0x09;0xd0;       (* 35 or rax,rdx *)
  0x48;0x89;0x06;       (* 38 mov [rsi],rax *)
  0xc3|]);;
let NC_GCD_EXEC = X86_MK_EXEC_RULE nc_gcd_mc;;

let NC_GCD_STEP_TAC first second =
  let inv = subst [first,`i:num`;second,`j:num`]
    `\s. read RSP s = stackpointer /\
         read (memory :> bytes64 stackpointer) s = returnaddress /\
         read RSI s = z /\ read RAX s = word i /\ read RDX s = word j` in
  ENSURES_SEQUENCE_TAC `pc + 6` inv THEN CONJ_TAC THENL
   [X86_SIM_TAC NC_GCD_EXEC (1--10) THEN
    ASM_SIMP_TAC[WORD_SUB; LT_IMP_LE] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    FIRST_X_ASSUM (MP_TAC o SPEC (mk_binop (rator(rator `1+2`)) first second)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [first;second]) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN (subst [first,`i:num`;second,`j:num`]
      `gcd(i,j) = gcd(a:num,b)`) (fun th -> REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[GCD_SUB; GCD_SYM; LT_IMP_LE; NOT_LT]];;

let NC_GCD_LOOP = prove
 (`!pc z stackpointer returnaddress.
     nonoverlapping (z,8) (stackpointer,8) /\
     nonoverlapping (z,8) (word pc,42)
     ==> !d a b. a+b = d /\ a < 2 EXP 64 /\ b < 2 EXP 64
       ==> ensures x86
         (\s. bytes_loaded s (word pc) nc_gcd_mc /\
              read RIP s = word (pc+6) /\ read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read RSI s = z /\ read RAX s = word a /\ read RDX s = word b)
         (\s. read RIP s = returnaddress /\
              read RSP s = word_add stackpointer (word 8) /\
              gcd(a,b) = val (read (memory :> bytes64 z) s))
         (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(z,8); memory :> bytes(stackpointer,8)])`,
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC num_WF THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word a:int64) = a /\ val(word b:int64) = b`
    STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT]; ALL_TAC] THEN
  ASM_CASES_TAC `a = 0` THENL
   [ASM_REWRITE_TAC[GCD_0] THEN X86_SIM_TAC NC_GCD_EXEC (1--5) THEN
    ASM_REWRITE_TAC[WORD_OR_0]; ALL_TAC] THEN
  ASM_CASES_TAC `b = 0` THENL
   [ASM_REWRITE_TAC[GCD_0] THEN X86_SIM_TAC NC_GCD_EXEC (1--7) THEN
    ASM_REWRITE_TAC[WORD_OR_0]; ALL_TAC] THEN
  ASM_CASES_TAC `a:num < b` THENL
   [NC_GCD_STEP_TAC `b-a:num` `a:num`;
    NC_GCD_STEP_TAC `a-b:num` `b:num`]);;
