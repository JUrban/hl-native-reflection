(* The first input is an array of 64-bit instructions. All fields are
   little-endian. Successful execution needs only the cells actually fetched. *)
needs "../../proof/vm.ml";;

let nc_decode = new_definition
 `nc_decode w =
   (w MOD 256, (w DIV 256) MOD 256, (w DIV 65536) MOD 256,
    (w DIV 16777216) MOD 256, w DIV 4294967296)`;;

let nc_fetch = new_definition
 `nc_fetch x i = nc_decode (bigdigit x i)`;;

let nc_suffix = new_definition
 `nc_suffix pr pc x <=> !i. pr (pc+i) = nc_fetch x i`;;

let NC_SUFFIX = prove
 (`!x. nc_suffix (nc_fetch x) 0 x`,
  REWRITE_TAC[nc_suffix; ADD_CLAUSES]);;

let NC_SUFFIX_HEAD = prove
 (`!pr pc w t.
    w < 2 EXP 64
    ==> nc_suffix pr pc (w + 2 EXP 64 * t)
    ==> pr pc = nc_decode w /\ nc_suffix pr (SUC pc) t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nc_suffix; nc_fetch] THEN
  DISCH_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [FIRST_X_ASSUM (MP_TAC o SPEC `0`) THEN
    ASM_SIMP_TAC[ADD_CLAUSES;bigdigit;MULT_CLAUSES;EXP;DIV_1;
      MOD_MULT_ADD;EXP_2_NE_0;MOD_LT];
    GEN_TAC THEN FIRST_X_ASSUM (MP_TAC o SPEC `SUC i`) THEN
    ASM_SIMP_TAC[BIGDIGIT_SUC;ADD_CLAUSES]]);;
