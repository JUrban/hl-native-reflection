(* Link the library once, leaving the eventual entry expression as a free
   suffix of the program numeral. A new task instantiates that theorem. *)
needs "../../proof/vm_program.ml";;

let nc_template_bits = `nc_template_bits:num`;;

let nc_suffix_tm pc t =
  list_mk_comb (`nc_suffix`,[nc_pr;nc_ix pc;t]);;

let nc_region start finish tail th =
  let program = Array.make (finish-start) None in
  do_list (fun tm ->
    if is_eq tm && is_comb(lhand tm) && rator(lhand tm) = nc_pr then
      let left,ins = dest_eq tm in
      let j = dest_small_numeral(rand left) - start in
      if program.(j) <> None then failwith "nc_region: conflicting code";
      program.(j) <- Some(nc_word_bits ins)) (hyp th);
  let rec close i tail th =
    if i < start then tail,th else
    let opt = program.(i-start) in
    let w = match opt with Some w -> w | None -> 0L in
    let top = tail = `0` in
    (* Split the conclusions before substituting the large suffix. *)
    let symbol = if top then `0` else `NUMERAL nc_tail` in
    let head = nc_cell_at i w symbol in
    let a,b = CONJ_PAIR (UNDISCH head) in
    let inst = INST [rand tail,nc_tail] in
    let a = inst a and b = inst b in
    let th' = PROVE_HYP b th in
    let th' = match opt with
      | None -> th'
      | Some _ -> EQ_MP (DEDUCT_ANTISYM_RULE a th') a in
    close (i-1) (rand(hd(hyp a))) th' in
  close (finish-1) tail th;;

let nc_prefix (entry,library) =
  let f,(pos,th) = hd library in
  let jump = mk_eq(mk_comb(nc_pr,`0`),
                   mk_pair(`1`,mk_pair(`0`,mk_pair(`0`,mk_pair(`0`,nc_ix entry))))) in
  let suffix = nc_suffix_tm entry `NUMERAL nc_template_bits` in
  let th = CONJ (ASSUME jump) (CONJ (ASSUME suffix) (nc_link library th)) in
  let bits,result = nc_region 0 entry `NUMERAL nc_template_bits` th in
  if hyp result <> [nc_suffix_tm 0 bits] then failwith "nc_prefix: open code";
  entry,f,pos,result;;

let nc_instantiate (entry,f,pos,prefix) input tm =
  if not(is_var input && type_of input = `:cval`) ||
     not(subset (frees tm) [input])
  then failwith "nc_instantiate: free variables";
  let jump,rest = dest_conj(concl prefix) in
  let call = SPEC nc_time (ASSUME(rand rest)) in
  let size,emit = nc_plan [f,(pos,call)] tm in
  let code = INST [`[]:cval list`,nc_rest] (emit entry [input]) in
  let final = entry+size in
  let rule = SPECL [nc_pr;nc_time;nc_ix entry;nc_ix final;input;tm] NC_VM_MAIN in
  let halt = lhand(rand(lhand(concl rule))) in
  let main = MP rule (CONJ (ASSUME jump) (CONJ (ASSUME halt) code)) in
  let main = GENL [nc_time;input] main in
  let suffix,th = nc_region entry (final+1) `0` (DISCH jump main) in
  if suffix = `0` then failwith "nc_instantiate: missing entry code";
  let a,b = CONJ_PAIR (INST [rand suffix,nc_template_bits] prefix) in
  let c,d = CONJ_PAIR b in
  let result = PROVE_HYP a (PROVE_HYP c (PROVE_HYP d (UNDISCH th))) in
  let x = rand(hd(hyp a)) in
  let result = INST [mk_comb(`nc_fetch`,x),nc_pr] result in
  let result = PROVE_HYP (SPEC x NC_SUFFIX) result in
  if hyp result <> [] then failwith "nc_instantiate: unresolved code";
  final+1,x,result;;
