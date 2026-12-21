(* The return points to a halt immediately after the entry jump.
   The length of either literal sequence can then vary independently.
   Only the calling convention of a three-argument function matters. *)
needs "../../proof/vm_literal.ml";;

let NC_ENTRY_PUSH = prove
 (`!pr n pc tok ret.
    pr pc = (4,0,0,0,ret)
    ==> nc_block pr n pc [tok] (SUC pc) [Cexp_num ret;tok]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NC_BLOCK_START THEN
  ASM_REWRITE_TAC[nc_step; nc_alu; LET_DEF; LET_END_DEF; ARITH; nc_pop]);;

let NC_ENTRY_DUP = prove
 (`!pr n pc x y ret tok.
    pr pc = (5,3,0,0,0)
    ==> nc_block pr n pc [x;y;ret;tok] (SUC pc) [tok;x;y;ret;tok]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NC_BLOCK_START THEN
  ASM_REWRITE_TAC[nc_step;nc_alu;LET_DEF;LET_END_DEF;ARITH;nc_pop] THEN
  REWRITE_TAC[ARITH_RULE `3 = SUC(SUC(SUC 0))`;EL;TL;HD]);;

let NC_CHAIN th = MATCH_MP (REWRITE_RULE[IMP_CONJ] NC_BLOCK_TRANS) th;;

let NC_LITERAL_TASK = prove
 (`!pr entry ret start pos f a b c x y.
    pr 0 = (1,0,0,0,entry) /\
    pr entry = (1,0,0,0,start) /\
    pr ret = (0,0,0,0,0) /\
    pr start = (4,0,0,0,ret) /\
    nc_suffix pr (SUC start) a /\
    (!n r vs t u v. nc_block pr n pos
        (CONS t (CONS u (CONS v (CONS (Cexp_num r) vs)))) r
        (CONS (f t u v) vs)) /\
    (!p q. nc_suffix p q c ==> p q = (5,3,0,0,0) /\ p (SUC q) = (1,0,0,0,pos))
    ==> nc_literal a b y /\ nc_literal b c x
    ==> (?tokens fuel. nc_run pr fuel 0 [tokens]) ==> (?tok. f tok x y = Cexp_num 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nc_literal] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "jump")
    (CONJUNCTS_THEN2 (LABEL_TAC "enter")
    (CONJUNCTS_THEN2 (LABEL_TAC "halt")
    (CONJUNCTS_THEN2 (LABEL_TAC "push")
    (CONJUNCTS_THEN2 (LABEL_TAC "at")
    (CONJUNCTS_THEN2 (LABEL_TAC "function") (LABEL_TAC "tail"))))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "y") (LABEL_TAC "x")) THEN
  DISCH_THEN(X_CHOOSE_THEN `tok:cval` (X_CHOOSE_THEN `n:num` ASSUME_TAC)) THEN
  EXISTS_TAC `tok:cval` THEN
  USE_THEN "y" (fun th -> USE_THEN "at" (MP_TAC o MATCH_MP th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (CONJUNCTS_THEN2 (LABEL_TAC "i") (LABEL_TAC "yb"))) THEN
  USE_THEN "x" (fun th -> USE_THEN "i" (MP_TAC o MATCH_MP th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 (LABEL_TAC "j") (LABEL_TAC "xb"))) THEN
  USE_THEN "tail" (fun th -> USE_THEN "j" (MP_TAC o MATCH_MP th)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dup") (LABEL_TAC "call")) THEN
  let pr = `pr:num->num#num#num#num#num` and n = `n:num` in
  MATCH_MP_TAC (REWRITE_RULE[GSYM CONJ_ASSOC;IMP_IMP]
    (SPECL [pr;n;`entry:num`;`ret:num`;`tok:cval`;`(f:cval->cval->cval->cval) tok x y`]
      NC_VM_MAIN)) THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  let next lab th = USE_THEN lab (fun h -> MATCH_MP_TAC(NC_CHAIN(MP th h))) in
  let lit lab vs = USE_THEN lab (fun h -> MATCH_MP_TAC(NC_CHAIN(SPECL [n;vs] h))) in
  next "enter" (SPECL [pr;n;`entry:num`;`[tok:cval]`;`start:num`] NC_BLOCK_JUMP) THEN
  next "push" (SPECL [pr;n;`start:num`;`tok:cval`;`ret:num`] NC_ENTRY_PUSH) THEN
  lit "yb" `[Cexp_num ret;tok]` THEN
  lit "xb" `[y;Cexp_num ret;tok]` THEN
  next "dup" (SPECL [pr;n;`j:num`;`x:cval`;`y:cval`;`Cexp_num ret`;`tok:cval`] NC_ENTRY_DUP) THEN
  next "call" (SPECL [pr;n;`SUC j`;`[tok;x;y;Cexp_num ret;tok]`;`pos:num`] NC_BLOCK_JUMP) THEN
  USE_THEN "function" MATCH_ACCEPT_TAC);;
