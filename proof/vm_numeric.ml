needs "../../proof/vm_long.ml";;
needs "../../proof/vm_storage.ml";;

let nc_num = new_definition
 `nc_num (a:int64) (b:int64) = val a + 2 EXP 64 * val b`;;

let nc_num_out = new_definition
 `nc_num_out pc x s <=>
    read RIP s = word(pc+0x3cb) \/
    read RIP s = word(pc+0x392) /\ ~(read RDX s = nc_pair_tag) /\
    x = nc_num (read RAX s) (read RDX s)`;;

let nc_numeric = new_definition
 `nc_numeric ip op f <=>
    !pc a b c d.
    ~(b = nc_pair_tag) /\ ~(d = nc_pair_tag)
    ==> ensures x86
        (\s. bytes_loaded s (word pc) nc_vm_mc /\
             read RIP s = word(pc+ip) /\ read RDI s = word op /\
             read RAX s = a /\ read RDX s = b /\ read R8 s = c /\ read R9 s = d)
        (\s. nc_num_out pc (f (nc_num a b) (nc_num c d)) s)
        (MAYCHANGE [RIP; RAX; RCX; RDX; R9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let NC_TAG = prove
 (`nc_pair_tag = word 18446744073709551615 /\
   val nc_pair_tag = 18446744073709551615 /\ ~(word 0 = nc_pair_tag)`,
  REWRITE_TAC[nc_pair_tag] THEN CONV_TAC WORD_REDUCE_CONV);;

let NC_FROM_NUM = prove
 (`!x h n a b. nc_repr h n x a b /\ ~(b = nc_pair_tag)
              ==> x = Cexp_num(nc_num a b)`,
  MATCH_MP_TAC cval_INDUCT THEN REWRITE_TAC[nc_repr; nc_num] THEN MESON_TAC[]);;

let NC_NUMERIC_TAC =
  REWRITE_TAC[nc_numeric; SOME_FLAGS; nc_num_out] THEN
  REPEAT STRIP_TAC;;

let NC_NUMERIC_SIM steps =
  X86_SIM_TAC NC_VM_EXEC (1--steps) THEN
  TRY DISJ2_TAC THEN REWRITE_TAC[NC_TAG; nc_num] THEN
  CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES];;
