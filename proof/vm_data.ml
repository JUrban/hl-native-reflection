(* The generated theorems use shared HOL terms for overlapping suffixes.
   Specialize a small rule before adding the next instruction. *)
needs "../../proof/vm_task.ml";;

let nc_num_var name = mk_var(name,`:num`);;
let nc_val_var name = mk_var(name,`:cval`);;

let nc_lit_word word =
  GENL [nc_pr;nc_num_var "nc_at"] (nc_vm_cell word false);;

let nc_lit_op op =
  let word = Int64.of_int (op + (1 lsl 16) + (2 lsl 24)) in
  let cell = nc_lit_word word in
  let bits = rand(lhand(snd(strip_forall(concl cell)))) in
  let rule = INST [bits,nc_num_var "c";`NUMERAL nc_tail`,nc_num_var "d";
                   nc_ix op,nc_num_var "op"] (SPEC_ALL NC_LITERAL_BINARY) in
  let a,rest = dest_conj (lhand(concl rule)) in
  let b,rest = dest_conj rest in
  let ge = EQT_ELIM(NUM_LE_CONV(rand rest)) in
  let req = mk_conj(a,b) in
  let u,v = CONJ_PAIR (ASSUME req) in
  let th = MP rule (CONJ u (CONJ v (CONJ cell ge))) in
  let th = CONV_RULE (RAND_CONV(REWR_CONV(nc_op_equation op))) th in
  bits,REWRITE_RULE[IMP_CONJ] (DISCH req th);;

let nc_lit_ops = map (fun op -> op,nc_lit_op op) [6;12;14];;

let nc_lit_atom n =
  let k = dest_small_numeral n in
  let word = Int64.logor 4L (Int64.shift_left (Int64.of_int k) 32) in
  let cell = nc_lit_word word in
  let bits = rand(lhand(snd(strip_forall(concl cell)))) in
  MP (SPECL [bits;`NUMERAL nc_tail`;n] NC_LITERAL_NUM) cell;;

let nc_lit_combine =
  let av,bv,xv,yv = nc_num_var "a",nc_num_var "b",nc_val_var "x",nc_val_var "y" in
  fun op a b tail x y left right ->
    let _,rule = assoc op nc_lit_ops in
    let sub = [a,av;b,bv;rand tail,nc_tail;x,xv;y,yv] in
    MP (MP (INST sub rule) right) left;;

let nc_literals =
  let nums = Hashtbl.create 128 in
  let rec build tm tail =
    let f,args = strip_comb tm in
    match fst(dest_const f),args with
    | "Cexp_num",[a] ->
        let size,lit = number a in
        let th = INST [rand tail,nc_tail] lit in
        size,lhand(rator(concl th)),th
    | name,[x;y] ->
        let op = assoc name nc_primops in
        let bits,_ = assoc op nc_lit_ops in
        let operand = vsubst [rand tail,nc_tail] bits in
        let nx,b,left = build x operand in
        let ny,a,right = build y b in
        let th = nc_lit_combine op a b tail x y left right in
        nx+ny+1,a,th
    | _ -> failwith "nc_literals: expected a literal"
  and number a =
    try Hashtbl.find nums a with Not_found ->
    let n = dest_numeral a in
    let result =
      if n </ Num.num_of_int (1 lsl 32) then 1,nc_lit_atom a else
      let small,eq = nc_expand_number n in
      let size,_,th = build small `NUMERAL nc_tail` in
      size,CONV_RULE (RAND_CONV(fun _ -> eq)) th in
    Hashtbl.add nums a result;
    result in
  build;;
