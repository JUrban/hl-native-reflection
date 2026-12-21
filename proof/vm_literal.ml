(* The instruction sequence for a literal can start anywhere. Its proof
   only mentions two suffixes, even if the literal contains many pairs. *)
needs "../../proof/vm_prefix.ml";;

let nc_literal = new_definition
 `nc_literal a b v <=>
    !pr pc. nc_suffix pr pc a ==>
      ?last. nc_suffix pr last b /\
             !n vs. nc_block pr n pc vs last (CONS v vs)`;;

let NC_LITERAL_NUM = prove
 (`!a b i.
     (!pr pc. nc_suffix pr pc a
          ==> pr pc = (4,0,0,0,i) /\ nc_suffix pr (SUC pc) b)
     ==> nc_literal a b (Cexp_num i)`,
  REWRITE_TAC[nc_literal] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`pr:num->num#num#num#num#num`;`pc:num`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EXISTS_TAC `SUC pc` THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN MATCH_MP_TAC NC_BLOCK_START THEN
  ASM_REWRITE_TAC[nc_step; nc_alu; LET_DEF; LET_END_DEF; ARITH; nc_pop]);;

let NC_LITERAL_BINARY = prove
 (`!a b c d x y op.
    nc_literal a b y /\ nc_literal b c x /\
    (!pr pc. nc_suffix pr pc c
        ==> pr pc = (op,0,1,2,0) /\ nc_suffix pr (SUC pc) d) /\ 4 <= op
    ==> nc_literal a d (nc_alu op 0 x y)`,
  REWRITE_TAC[nc_literal] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "y")
    (CONJUNCTS_THEN2 (LABEL_TAC "x") (CONJUNCTS_THEN2 (LABEL_TAC "op") ASSUME_TAC))) THEN
  MAP_EVERY X_GEN_TAC [`pr:num->num#num#num#num#num`;`pc:num`] THEN
  DISCH_TAC THEN
  USE_THEN "y" (fun th -> FIRST_ASSUM (MP_TAC o MATCH_MP th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "yb"))) THEN
  USE_THEN "x" (fun th -> FIRST_ASSUM (MP_TAC o MATCH_MP th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xb"))) THEN
  USE_THEN "op" (fun th -> FIRST_ASSUM (MP_TAC o MATCH_MP th)) THEN STRIP_TAC THEN EXISTS_TAC `SUC r` THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`n:num`;`vs:cval list`] THEN
  USE_THEN "yb" (fun yb -> USE_THEN "xb" (fun xb ->
    MATCH_MP_TAC (MATCH_MP (REWRITE_RULE[IMP_CONJ] NC_BLOCK_TRANS)
      (SPECL [`n:num`;`vs:cval list`] yb)) THEN
    MATCH_MP_TAC (MATCH_MP (REWRITE_RULE[IMP_CONJ] NC_BLOCK_TRANS)
      (SPECL [`n:num`;`CONS (y:cval) vs`] xb)))) THEN
  MP_TAC (SPECL [`pr:num->num#num#num#num#num`;`n:num`;`r:num`;
      `CONS (x:cval) (CONS y vs)`;`op:num`;`0`;`1`;`2`;`0`] NC_BLOCK_ALU) THEN
  ASM_REWRITE_TAC[ARITH_RULE `2 = SUC(SUC 0)`;ONE;EL;TL;HD;nc_pop]);;
