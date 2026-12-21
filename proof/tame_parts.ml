needs "../../proof/tame_zero.ml";;
needs "../tame/rn7_arch.ml";;
needs "../tame/parts7.ml";;

let NC_FIRST_DROP = prove
 (`!l:(xgt7)list n. APPEND (x_first7 l n) (x_drop7 l n) = l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[x_first7;x_drop7;APPEND] THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[NOT_SUC;APPEND]);;

let NC_DROP_ADD = prove
 (`!l:(xgt7)list i n. x_drop7 (x_drop7 l i) n = x_drop7 l (i + n)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[x_drop7] THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[x_drop7;ADD;NOT_SUC;SUC_SUB1]);;
