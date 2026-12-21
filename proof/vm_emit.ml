(* The emitter builds an ordinary HOL theorem. Its hypotheses state
   exactly which instruction words have to be present in the image. *)
needs "../../proof/vm_call.ml";;

let nc_pr = `nc_pr:num->num#num#num#num#num`;;
let nc_time = `nc_time:num`;;
let nc_rest = `nc_rest:cval list`;;
let nc_cv = `Cexp_num`;;
let nc_ix = mk_small_numeral;;
let nc_lit n = mk_comb(nc_cv,nc_ix n);;
let nc_stack xs = itlist mk_cons xs nc_rest;;

let nc_join a b = MATCH_MP NC_BLOCK_TRANS (CONJ a b);;
let nc_pack2 l r = LAND_CONV l THENC RAND_CONV r;;

let NC_EL_CONV =
  let base = REWR_CONV (CONJUNCT1 EL) THENC REWR_CONV HD in
  let rec go tm =
    if lhand tm = `0` then base tm
    else (LAND_CONV num_CONV THENC REWR_CONV NC_BLOCK_EL THENC go) tm in
  go;;

let NC_POP_CONV =
  let base = REWR_CONV (CONJUNCT1 nc_pop) in
  let rec go tm =
    if lhand tm = `0` then base tm
    else (LAND_CONV num_CONV THENC REWR_CONV NC_BLOCK_POP THENC go) tm in
  go;;

let nc_op_equation =
  let table = Array.init 17 (fun n ->
    GEN_ALL (REWRITE_RULE[ARITH] (INST [nc_ix n,`op:num`] (SPEC_ALL nc_alu)))) in
  fun n -> Array.get table n;;

let nc_emit_alu pc xs op i j d imm =
  if op < 4 || op > 16 || imm < 0 || imm >= 1 lsl 32 ||
     exists (fun n -> n < 0 || n >= 256) [i;j;d] ||
     max i j >= length xs || d > length xs
  then failwith "nc_emit_alu: operand range";
  let th = SPECL ([nc_pr;nc_time;nc_ix pc;nc_stack xs] @
                  map nc_ix [op;i;j;d;imm]) NC_BLOCK_ALU in
  let eq,ok = dest_conj (lhand (concl th)) in
  let step = MP th (CONJ (ASSUME eq) (EQT_ELIM(NUM_LE_CONV ok))) in
  let operate = nc_pack2 NC_EL_CONV NC_EL_CONV THENC
                REWR_CONV (nc_op_equation op) in
  CONV_RULE (nc_pack2 NUM_SUC_CONV (nc_pack2 operate NC_POP_CONV)) step;;

let nc_emit_jump pc xs imm =
  let th = SPECL [nc_pr;nc_time;nc_ix pc;nc_stack xs;nc_ix imm]
                 NC_BLOCK_JUMP in
  UNDISCH th;;

let nc_emit_return pc xs d ret =
  let th = SPECL [nc_pr;nc_time;nc_ix pc;nc_stack xs;nc_ix d;ret]
                 NC_BLOCK_RETURN in
  let th = CONV_RULE (LAND_CONV (nc_pack2
    (RAND_CONV (funpow 3 RAND_CONV (LAND_CONV NUM_SUC_CONV)))
    (LAND_CONV NC_EL_CONV))) th in
  let eq,known = dest_conj (lhand (concl th)) in
  let step = MP th (CONJ (ASSUME eq) (REFL(lhand known))) in
  CONV_RULE (RAND_CONV (nc_pack2 (REWR_CONV HD)
    (LAND_CONV NUM_SUC_CONV THENC NC_POP_CONV))) step;;
