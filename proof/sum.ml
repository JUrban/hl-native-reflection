needs "../../proof/examples.ml";;

let nc_byte_sum = new_definition
 `nc_byte_sum a = nsum (0..7) (\i. (a DIV 2 EXP (8*i)) MOD 256)`;;

let NC_BYTE_SUM_BOUND = prove
 (`!a. nc_byte_sum a < 2 EXP 64`,
  GEN_TAC THEN REWRITE_TAC[nc_byte_sum] THEN MATCH_MP_TAC LET_TRANS THEN
  EXISTS_TAC `nsum (0..7) (\i. 255)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_LE THEN REWRITE_TAC[FINITE_NUMSEG] THEN
    REPEAT STRIP_TAC THEN ARITH_TAC;
    REWRITE_TAC[NSUM_CONST_NUMSEG] THEN CONV_TAC NUM_REDUCE_CONV]);;

let nc_sum_mc =
  let round = [0x48;0x89;0xc1;                     (* mov rcx,rax *)
               0x48;0x81;0xe1;0xff;0;0;0;          (* and rcx,255 *)
               0x48;0x01;0xca;                     (* add rdx,rcx *)
               0x48;0xc1;0xe8;8] in                (* shr rax,8 *)
  define_word_list "nc_sum_mc" (term_of_array (Array.of_list
    ([0x48;0x8b;0x01;0x31;0xd2] @                  (* mov rax,[rcx] / xor edx,edx *)
     flat (replicate round 8) @ [0x48;0x89;0x16;0xc3])));;
let NC_SUM_EXEC = X86_MK_EXEC_RULE nc_sum_mc;;

let NC_SUM = prove
 (`nc_computes nc_sum_mc 1 0 1 0 F (\a b r. nc_byte_sum a = r)`,
  NC_SMALL_TAC NC_SUM_EXEC THEN
  X86_SIM_TAC ~preprocess_tac:NC_READ_TAC NC_SUM_EXEC (1--36) THEN
  REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_64; WORD_USHR_COMPOSE;
    CONV_RULE NUM_REDUCE_CONV (SPEC `8` (ISPEC `w:int64` VAL_WORD_AND_MASK_WORD));
    VAL_WORD_USHR] THEN CONV_TAC MOD_DOWN_CONV THEN
  SUBGOAL_THEN `val(word a:int64) = a` SUBST1_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM(MATCH_MP MOD_LT (SPEC `a:num` NC_BYTE_SUM_BOUND))] THEN
  REWRITE_TAC[nc_byte_sum; DIV_DIV] THEN
  CONV_TAC (ONCE_DEPTH_CONV EXPAND_NSUM_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIV_1; ADD_ASSOC]);;
