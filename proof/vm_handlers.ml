needs "../../proof/vm_quotient.ml";;
needs "../../proof/vm_add.ml";;
needs "../../proof/vm_sub.ml";;
needs "../../proof/vm_mul.ml";;

let nc_value_out = new_definition
 `nc_value_out pc h n x s <=>
    read RIP s = word(pc+0x3cb) \/
    read RIP s = word(pc+0x392) /\ nc_repr h n x (read RAX s) (read RDX s)`;;

let nc_handler = new_definition
 `nc_handler ip op <=>
    !pc h n x y a b c d imm.
     nc_repr h n x a b /\ nc_repr h n y c d /\
     (op < 11 \/ ~(b = nc_pair_tag) /\ ~(d = nc_pair_tag))
     ==> ensures x86
        (\s. bytes_loaded s (word pc) nc_vm_mc /\
             read RIP s = word(pc+ip) /\ read RDI s = word op /\
             read RAX s = a /\ read RDX s = b /\ read R8 s = c /\ read R9 s = d)
        (nc_value_out pc h n (nc_alu op imm x y))
        (MAYCHANGE [RIP; RAX; RCX; RDX; R9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let NC_NUMERIC_HANDLER = prove
 (`!ip op f.
     nc_numeric ip op f /\ 11 <= op /\
     (!a b imm. nc_alu op imm (Cexp_num a) (Cexp_num b) = Cexp_num(f a b))
     ==> nc_handler ip op`,
  REWRITE_TAC[nc_handler;nc_numeric] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x = Cexp_num(nc_num a b) /\ y = Cexp_num(nc_num c d)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[NC_FROM_NUM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ENSURES_POSTCONDITION_TAC `\s. nc_num_out pc (f (nc_num a b) (nc_num c d)) s` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[nc_num_out; nc_value_out; nc_num; nc_repr];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let NC_MAKE_HANDLER th =
  let _,args = strip_comb(concl th) in
  MATCH_MP (SPECL args NC_NUMERIC_HANDLER)
    (CONJ th (prove(rand(lhand(concl(SPECL args NC_NUMERIC_HANDLER))),
      REWRITE_TAC[nc_alu;cexp_less_def;cexp_add_def;cexp_sub_def;
                  cexp_mul_def;cexp_div_def;cexp_mod_def; ARITH] THEN
      CONV_TAC NUM_REDUCE_CONV)));;

let NC_ARITH_HANDLERS =
  map NC_MAKE_HANDLER [NC_LESS;NC_PLUS;NC_MINUS;NC_TIMES;NC_QUOTIENT;NC_REMAINDER];;
