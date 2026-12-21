needs "../../proof/vm_body.ml";;

let NC_VM_MACHINE = prove
 (`!m n. m < 2 EXP 64 /\ n < 2 EXP 64 ==>
    nc_computes nc_vm_mc m n 0 67108864 T
       (\program stream output. nc_accept program)`,
  REWRITE_TAC[nc_computes;nc_layout;fst NC_VM_EXEC;ALLPAIRS;ALL;
      C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ARITH_RULE `0 < 2 EXP 64`] THEN
  MAP_EVERY X_GEN_TAC [`pc:num`;`x:int64`;`y:int64`;`z:int64`] THEN
  WORD_FORALL_OFFSET_TAC 67108864 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`;`ra:int64`;`program:num`;`stream:num`] THEN STRIP_TAC THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const c)) c)
      [`RBX`;`RBP`;`R12`;`R13`;`R14`;`R15`] THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN
  ENSURES_INIT_TAC "s0" THEN NC_VSTEPS 1 12 THEN
  MP_TAC (SPECL [`pc:num`;`word_add stackpointer (word 67108816):int64`;`m:num`;
      `x:int64`;`program:num`;`n:num`] NC_BODY) THEN
  REWRITE_TAC[nc_frame;nc_hp;SOME_FLAGS;BIGNUM_FROM_MEMORY_BYTES;
    WORD_RULE `word_sub (word_add s n) n:int64 = s`] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  X86_BIGSTEP_TAC NC_VM_EXEC "s13" THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN
  NC_VSTEPS 14 20 THEN NC_VFINISH);;
