(* Build a canonical HOL numeral as a shared chain of limbs. Only local
   equalities about one instruction and its symbolic suffix require
   arithmetic. A long certificate must not be re-divided for every fetch. *)
needs "../../proof/vm_image.ml";;
needs "../../proof/vm_compile.ml";;

let NC_BIT0 = prove
 (`!t. NUMERAL (BIT0 t) = 0 + 2 * NUMERAL t`,
  GEN_TAC THEN CONV_TAC (LAND_CONV (REWR_CONV NUMERAL THENC REWR_CONV BIT0)
   THENC RAND_CONV (RAND_CONV (RAND_CONV (REWR_CONV NUMERAL)))) THEN
  ARITH_TAC);;

let NC_BIT1 = prove
 (`!t. NUMERAL (BIT1 t) = 1 + 2 * NUMERAL t`,
  GEN_TAC THEN CONV_TAC (LAND_CONV (REWR_CONV NUMERAL THENC REWR_CONV BIT1)
   THENC RAND_CONV (RAND_CONV (RAND_CONV (REWR_CONV NUMERAL)))) THEN
  ARITH_TAC);;

let NC_PACK_JOIN = prove
 (`!a b i j x y z:num.
      x = a + i * y /\ y = b + j * z
      ==> x = (a + i * b) + (i * j) * z`,
  SIMP_TAC[LEFT_ADD_DISTRIB; MULT_ASSOC; ADD_ASSOC]);;

let nc_tail = `nc_tail:num`;;

let nc_limb_rule =
  let cache = Hashtbl.create 1024 in
  let rec build width w =
    try Hashtbl.find cache (width,w) with Not_found ->
    let th =
      if width = 1 then SPEC nc_tail (if w = 0L then NC_BIT0 else NC_BIT1)
      else
        let n = width/2 in
        let mask = Int64.pred (Int64.shift_left 1L n) in
        let lo = build n (Int64.logand mask w)
        and hi = build n (Int64.shift_right_logical w n) in
        let lo = INST [rand(lhand(concl hi)),nc_tail] lo in
        let both = MATCH_MP NC_PACK_JOIN (CONJ lo hi) in
        CONV_RULE (RAND_CONV (nc_pack2 NUM_REDUCE_CONV (LAND_CONV NUM_MULT_CONV))) both in
    Hashtbl.add cache (width,w) th; th in
  build 64;;

let nc_word_bits ins =
  let op,t = dest_pair ins in
  let i,t = dest_pair t in
  let j,t = dest_pair t in
  let d,k = dest_pair t in
  let to_int bound t =
    let n = dest_small_numeral t in
    if n < 0 || n >= bound then failwith "nc_word_bits" else n in
  let lo = itlist (fun t w -> to_int 256 t + 256*w) [op;i;j;d] 0 in
  Int64.logor (Int64.of_int lo)
    (Int64.shift_left (Int64.of_int (to_int (1 lsl 32) k)) 32);;

let nc_vm_cell =
  let cache = Hashtbl.create 1024 in
  fun word top ->
    try Hashtbl.find cache (word,top) with Not_found ->
    let pack = nc_limb_rule word in
    let w = lhand(rand(concl pack)) and pc = `nc_at:num` in
    let t = if top then `0` else `NUMERAL nc_tail` in
    let unpack = SPECL [nc_pr;pc;w;t] NC_SUFFIX_HEAD in
    let th = MP unpack (EQT_ELIM(NUM_REDUCE_CONV (lhand(concl unpack)))) in
    let encode = if top then NUM_REDUCE_CONV else
      (RAND_CONV (LAND_CONV NUM_EXP_CONV) THENC REWR_CONV (SYM pack)) in
    let th = CONV_RULE
      (nc_pack2 (RAND_CONV encode)
        (LAND_CONV (RAND_CONV (REWR_CONV nc_decode THENC NUM_REDUCE_CONV)))) th in
    Hashtbl.add cache (word,top) th; th;;

let nc_cell_at n word suffix =
  let th = INST [nc_ix n,`nc_at:num`] (nc_vm_cell word (suffix = `0`)) in
  let th = CONV_RULE (RAND_CONV (RAND_CONV (LAND_CONV NUM_SUC_CONV))) th in
  INST [rand suffix,nc_tail] th;;

(* Reject conflicting instruction requirements even in unreachable code. *)
let nc_image words th =
  let program = Array.make words None in
  do_list (fun tm ->
    let left,ins = dest_eq tm in
    if rator left <> nc_pr then failwith "nc_image: unresolved assumption";
    let i = dest_small_numeral(rand left) in
    if program.(i) <> None then failwith "nc_image: conflicting code";
    program.(i) <- Some(nc_word_bits ins)) (hyp th);
  let rec close i tail th =
    if i < 0 then
      let fetch = mk_comb(`nc_fetch`,tail) in
      let th = INST [fetch,nc_pr] th in
      let result = PROVE_HYP (SPEC tail NC_SUFFIX) th in
      if hyp result <> [] then failwith "nc_image: residual assumptions";
      tail,result
    else
      let w = match program.(i) with Some w -> w | None -> 0L in
      let head = nc_cell_at i w tail in
      let a,b = CONJ_PAIR (UNDISCH head) in
      let th = PROVE_HYP a (PROVE_HYP b th) in
      close (i-1) (rand(lhand(concl head))) th in
  close (words-1) `0` th;;
