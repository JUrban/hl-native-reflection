needs "../../proof/vm_memory.ml";;
needs "../../proof/vm_equal.ml";;

let NC_HEAP_READ_TAC off =
  let k = mk_small_numeral off in
  let addr = mk_numeral (pow2 64 -/ Num.num_of_int (67108816 - off)) in
  let neg = prove(subst [addr,`u:num`;mk_small_numeral(67108816-off),`w:num`]
      `word u:int64 = word_neg(word w)`, CONV_TAC WORD_REDUCE_CONV) in
  SUBGOAL_THEN (subst [addr,`u:num`;k,`k:num`]
    `read (memory :> bytes64 (word_add stk (word (1 * val(a:int64) + u)))) s0 =
     (h:num->int64)(val(a:int64) + k)`) (ASSUME_TAC o REWRITE_RULE[ADD_CLAUSES]) THENL
   [MP_TAC (AP_THM (ASSUME `nc_words (nc_hp stk) s0 = h`) (mk_binop (rator(rator `1+1`)) `val(a:int64)` k)) THEN
    REWRITE_TAC[nc_words;nc_hp] THEN
    MATCH_MP_TAC (MESON[] `x = y ==> y = z ==> x = z`) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[neg; WORD_ADD;WORD_VAL; MULT_CLAUSES] THEN CONV_TAC WORD_RULE;
    ALL_TAC];;

let NC_PICK_TAC k =
  REWRITE_TAC[nc_select; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM (MP_TAC o MATCH_MP NC_REPR_CASES) THEN
  COND_CASES_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THENL
   [NC_HEAP_READ_TAC k THEN NC_HEAP_READ_TAC (k+8); ALL_TAC] THEN
  NC_VSTEPS 1 2 THEN NC_VBRANCH_TAC THEN NC_CMP_WORDS THENL
   [ASM_MESON_TAC[];ALL_TAC;ALL_TAC;ASM_MESON_TAC[]] THEN
  NC_VSTEPS 3 5 THEN NC_VFINISH THEN
  REWRITE_TAC[cexp_fst_def; cexp_snd_def; nc_repr; NC_TAG; VAL_WORD_0; ARITH] THEN
  MATCH_MP_TAC NC_REPR_MONO THEN EXISTS_TAC `val(a:int64)` THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;;

let NC_FIRST = prove
 (`nc_select 0x25c Cexp_fst`, NC_PICK_TAC 0);;

let NC_SECOND = prove
 (`nc_select 0x27b Cexp_snd`, NC_PICK_TAC 16);;
