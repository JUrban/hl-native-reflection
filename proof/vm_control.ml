needs "../../proof/vm_fetch.ml";;

let NC_JUMP = prove
 (`!pc dest.
     ensures x86
        (\s. bytes_loaded s (word pc) nc_vm_mc /\ read RIP s = word(pc+0x1e7) /\
             read R10 s = word dest)
        (\s. read RIP s = word(pc+0xac) /\ read R13 s = word dest)
        (MAYCHANGE [RIP; R13] ,, MAYCHANGE [events])`,
  GEN_TAC THEN GEN_TAC THEN X86_SIM_TAC NC_VM_EXEC (1--2));;

let NC_LITERAL = prove
 (`!pc imm h n.
     imm < 4294967296 ==>
     ensures x86
        (\s. bytes_loaded s (word pc) nc_vm_mc /\ read RIP s = word(pc+0x212) /\
             read R10 s = word imm)
        (nc_value_out pc h n (Cexp_num imm))
        (MAYCHANGE [RIP; RAX; RDX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS;nc_value_out] THEN REPEAT STRIP_TAC THEN
  X86_SIM_TAC NC_VM_EXEC (1--3) THEN ASM_REWRITE_TAC[nc_value_out] THEN DISJ2_TAC THEN
  ASM_SIMP_TAC[nc_repr; NC_TAG; VAL_WORD_0; VAL_WORD; MOD_LT; DIMINDEX_64;
    MULT_CLAUSES; ADD_CLAUSES; ARITH_RULE `n < 4294967296 ==> n < 2 EXP 64`] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let NC_NONZERO = prove
 (`!x h n a b. nc_repr h n x a b ==>
     (Cexp_if x (Cexp_num 1) (Cexp_num 0) = Cexp_num 1 <=>
      ~(b = nc_pair_tag) /\ ~(val (word_or a b) = 0))`,
  MATCH_MP_TAC cval_INDUCT THEN CONJ_TAC THENL
   [INDUCT_TAC; ALL_TAC] THEN
  REWRITE_TAC[cexp_if_def; nc_repr; injectivity "cval"; ARITH; VAL_WORD_OR_EQ_0] THEN
  REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  REPEAT GEN_TAC THEN ASM_REWRITE_TAC[] THEN TRY (DISCH_THEN STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let NC_COND = prove
 (`!pc dest ip h n x a b.
     nc_repr h n x a b ==>
     ensures x86
        (\s. bytes_loaded s (word pc) nc_vm_mc /\ read RIP s = word(pc+0x1d8) /\
             read R10 s = word dest /\ read R13 s = word ip /\
             read RAX s = a /\ read RDX s = b)
        (\s. read RIP s = word(pc+0xac) /\
             read R13 s = word(if Cexp_if x (Cexp_num 1) (Cexp_num 0) = Cexp_num 1
                               then ip else dest))
        (MAYCHANGE [RIP; RAX; R13] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM (fun th -> REWRITE_TAC[MATCH_MP NC_NONZERO th]) THEN
  ENSURES_INIT_TAC "s0" THEN NC_VSTEPS 1 2 THEN NC_VBRANCH_TAC THEN NC_CMP_WORDS THENL
   [NC_VSTEPS 3 4 THEN NC_VFINISH;
    NC_VSTEPS 3 4 THEN NC_VBRANCH_TAC THENL
     [NC_VFINISH; NC_VSTEPS 5 6 THEN NC_VFINISH]]);;
