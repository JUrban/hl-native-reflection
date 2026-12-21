needs "../../proof/mini.ml";;
needs "../../proof/examples.ml";;

let nc_mini_mc = define_assert_from_elf "nc_mini_mc" "../mini.o"
 [0x48;0x8b;0x39;0xb8;1;0;0;0;0x48;0x85;0xff;0x74;0x3a;
  0x48;0x81;0xff;1;0;0;0x40;0x73;0x31;
  0x4c;0x8d;4;0x3f;0xba;1;0;0;0;0x45;0x31;0xc9;
  0x4c;0x89;0xc1;0x48;0x29;0xd1;0x48;0x0f;0xaf;0xca;
  0x4c;1;0xc1;0x48;0xff;0xc1;0x49;0x39;0xc9;0x4c;0x0f;0x42;0xc9;
  0x48;0x83;0xc2;2;0x4c;0x39;0xc2;0x72;0xe0;
  0x4c;0x89;0x0e;0x31;0xc0;0xc3];;
let NC_MINI_EXEC = X86_MK_EXEC_RULE nc_mini_mc;;

let NC_BOX_BOUND = prove
 (`!k i. k <= 2 EXP 30 /\ i < k ==> nc_box k i < 2 EXP 64`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nc_box] THEN
  SUBGOAL_THEN `(2*i+1)*(2*k-(2*i+1)) <= 2 EXP 31 * 2 EXP 31` ASSUME_TAC THENL
   [MATCH_MP_TAC LE_MULT2 THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let NC_MAX_BOUND = prove
 (`!k n. k <= 2 EXP 30 /\ n <= k ==> nc_max k n < 2 EXP 64`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[nc_max] THENL
   [ARITH_TAC; STRIP_TAC THEN REWRITE_TAC[ARITH_RULE `MAX a b < n <=> a < n /\ b < n`] THEN
    CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC; MATCH_MP_TAC NC_BOX_BOUND] THEN
    ASM_ARITH_TAC]);;

let NC_MINI = prove
 (`nc_computes nc_mini_mc 1 0 1 0 T
    (\k b r. 0 < k /\ k <= 2 EXP 30 /\ nc_max k k = r)`,
  NC_SMALL_TAC NC_MINI_EXEC THEN
  ASM_CASES_TAC `a < 2 EXP 64` THENL
   [ALL_TAC; REWRITE_TAC[ensures] THEN REPEAT STRIP_TAC THEN
    ASM_MESON_TAC[REWRITE_RULE[DIMINDEX_64] (ISPEC `v:int64` VAL_BOUND)]] THEN
  SUBGOAL_THEN `val(word a:int64) = a` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT]; ALL_TAC] THEN
  ASM_CASES_TAC `a = 0` THENL
   [X86_SIM_TAC ~preprocess_tac:NC_READ_TAC NC_MINI_EXEC (1--5) THEN
    CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
  ASM_CASES_TAC `a < 1073741825` THENL
   [ALL_TAC;
    X86_SIM_TAC ~preprocess_tac:NC_READ_TAC NC_MINI_EXEC (1--7) THEN
    CONV_TAC WORD_REDUCE_CONV] THEN
  SUBGOAL_THEN `a <= 2 EXP 30 /\ a <= 1073741824` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  VAL_INT64_TAC `2*a` THEN VAL_INT64_TAC `2*a+1` THEN
  SUBGOAL_THEN `~(2*a+1 < 2*a)` ASSUME_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  ENSURES_WHILE_UP_TAC `a:num` `pc + 0x22` `pc + 0x3d`
   `\i s. read RSP s = stackpointer /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read RSI s = z /\ read R8 s = word (2*a) /\
          read RDX s = word (2*i+1) /\ read R9 s = word (nc_max a i)` THEN
  ASM_REWRITE_TAC[LT_NZ] THEN REPEAT CONJ_TAC THENL
   [X86_SIM_TAC ~preprocess_tac:NC_READ_TAC NC_MINI_EXEC (1--9) THEN
    REWRITE_TAC[nc_max; MULT_2; ADD_CLAUSES] THEN CONV_TAC WORD_RULE;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN X86_SIM_TAC NC_MINI_EXEC (1--8) THEN
    CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
    SUBGOAL_THEN
     `word_add (word_add
        (word_mul (word_sub (word (2*a)) (word (2*i+1))) (word (2*i+1)))
        (word (2*a))) (word 1):int64 = word (nc_box a i)` SUBST1_TAC THENL
     [SUBGOAL_THEN `2*i+1 <= 2*a` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ASM_REWRITE_TAC[nc_box; WORD_ADD; WORD_MUL; WORD_SUB] THEN
        CONV_TAC WORD_RULE]; ALL_TAC] THEN
    SUBGOAL_THEN `nc_box a i < 2 EXP 64 /\ nc_max a i < 2 EXP 64`
      STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [MATCH_MP_TAC NC_BOX_BOUND; MATCH_MP_TAC NC_MAX_BOUND] THEN
      ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT; GSYM ADD1; nc_max;
        ARITH_RULE `MAX m n = if m < n then n else m`] THEN
    COND_CASES_TAC THEN REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN VAL_INT64_TAC `2*i+1` THEN
    SUBGOAL_THEN `2*i+1 < 2*a` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    X86_SIM_TAC NC_MINI_EXEC (1--2);
    X86_SIM_TAC NC_MINI_EXEC (1--5) THEN
    ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT; NC_MAX_BOUND; LE_REFL]]);;
