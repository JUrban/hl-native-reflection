needs "../../proof/contract.ml";;

let NC_SMALL_TAC exec =
  REWRITE_TAC[fst exec; nc_computes; nc_layout; WORD_SUB_0; ADD_CLAUSES;
              MULT_CLAUSES; ALLPAIRS; ALL; C_ARGUMENTS; C_RETURN;
              BIGNUM_FROM_MEMORY_SING;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; bignum] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC;;

let NC_READ_TAC =
  SUBGOAL_THEN `read (memory :> bytes64 x) s0 = word a` ASSUME_TAC THENL
   [ASM_MESON_TAC[WORD_VAL]; ALL_TAC];;

(* mov rax,[rcx] / mov [rsi],rax / ret *)
let nc_copy_mc = new_definition
 `nc_copy_mc:byte list =
   [word 0x48; word 0x8b; word 0x01;
    word 0x48; word 0x89; word 0x06; word 0xc3]`;;
let NC_COPY_EXEC = X86_MK_EXEC_RULE nc_copy_mc;;

let NC_COPY = prove
 (`nc_computes nc_copy_mc 1 0 1 0 F (\a b r. a = r)`,
  NC_SMALL_TAC NC_COPY_EXEC THEN X86_SIM_TAC ~preprocess_tac:NC_READ_TAC NC_COPY_EXEC (1--3) THEN
  ASM_MESON_TAC[]);;
