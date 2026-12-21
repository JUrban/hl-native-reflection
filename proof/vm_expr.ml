(* A plan gives its instruction count and a proof constructor parameterized
   by the current address and symbolic stack. Evaluating an expression pushes
   its value and preserves all previous slots. *)
needs "../../proof/vm_emit.ml";;

let nc_primops =
 ["Cexp_pair",6; "Cexp_fst",7; "Cexp_snd",8; "Cexp_ispair",9;
  "Cexp_eq",10; "Cexp_less",11; "Cexp_add",12; "Cexp_sub",13;
  "Cexp_mul",14; "Cexp_div",15; "Cexp_mod",16];;

let nc_push_corollary th eq =
  CONV_RULE (RAND_CONV (LAND_CONV (fun _ -> eq))) th;;

let nc_emit_branch_to pc xs last imm a j x y left right =
  let th = SPECL [nc_pr;nc_time;nc_ix pc;nc_stack xs;nc_ix imm;a;
                  nc_stack last;nc_ix j;x;y] NC_BLOCK_IF in
  let th = CONV_RULE (LAND_CONV (RAND_CONV (LAND_CONV
    (RATOR_CONV (RATOR_CONV (RATOR_CONV (RAND_CONV NUM_SUC_CONV))))))) th in
  let eq = lhand(lhand(concl th)) in
  MP th (CONJ (ASSUME eq) (CONJ left right));;

let nc_emit_branch pc xs = nc_emit_branch_to pc xs xs;;

let nc_expand_number n =
  let radix = Num.num_of_int (1 lsl 30) in
  let high = mk_comb(nc_cv,mk_numeral (Num.quo_num n radix))
  and low = mk_comb(nc_cv,mk_numeral (Num.mod_num n radix)) in
  let tm = list_mk_comb (`Cexp_add`,
    [list_mk_comb (`Cexp_mul`,[high;nc_lit (1 lsl 30)]);low]) in
  let eq = (REWRITE_CONV[cexp_add_def;cexp_mul_def] THENC
            RAND_CONV NUM_REDUCE_CONV) tm in
  tm,eq;;

let rec nc_plan functions tm =
  if is_var tm then
    1,(fun pc xs -> nc_emit_alu pc xs 5 (index tm xs) 0 0 0)
  else if is_let tm then
    let bindings,body = dest_let tm in
    let v,rhs = hd bindings in
    if length bindings <> 1 || not(is_var v) then failwith "nc_plan: let";
    let x = genvar `:cval` in
    let body = vsubst [x,v] body in
    let nr,er = nc_plan functions rhs and nb,eb = nc_plan functions body in
    nr+nb+1,(fun pc xs ->
      let th = nc_join (er pc xs) (INST [rhs,x] (eb (pc+nr) (x::xs))) in
      let th = nc_push_corollary th (SYM (let_CONV tm)) in
      nc_join th (nc_emit_alu (pc+nr+nb) (tm::rhs::xs) 5 0 0 2 0))
  else
    let f,args = strip_comb tm in
    let name = fst(dest_const f) in
    match name,args with
    | "Cexp_num",[a] ->
        let n = dest_numeral a in
        if n </ Num.num_of_int (1 lsl 32) then
          1,(fun pc xs -> nc_emit_alu pc xs 4 0 0 0 (Num.int_of_num n))
        else
          let small,eq = nc_expand_number n in
          let size,emit = nc_plan functions small in
          size,(fun pc xs -> nc_push_corollary (emit pc xs) eq)
    | "Cexp_if",[a;x;y] ->
        let na,ea = nc_plan functions a
        and nx,ex = nc_plan functions x
        and ny,ey = nc_plan functions y in
        na+nx+ny+2,(fun pc xs ->
          let start = pc+na+1 in
          let alt = start+nx+1 in
          let finish = alt+ny in
          let left = nc_join (ex start xs) (nc_emit_jump (start+nx) (x::xs) finish) in
          nc_join (ea pc xs) (nc_emit_branch (start-1) xs alt a finish x y
                               left (ey alt xs)))
    | _,[a] when can (assoc name) nc_primops ->
        let n,emit = nc_plan functions a in
        n+1,(fun pc xs ->
          nc_join (emit pc xs) (nc_emit_alu (pc+n) (a::xs)
                                (assoc name nc_primops) 0 0 1 0))
    | _,[a;b] when can (assoc name) nc_primops ->
        let na,ea = nc_plan functions a and nb,eb = nc_plan functions b in
        na+nb+1,(fun pc xs ->
          let th = nc_join (eb pc xs) (ea (pc+nb) (b::xs)) in
          nc_join th (nc_emit_alu (pc+nb+na) (a::b::xs)
                        (assoc name nc_primops) 0 1 2 0))
    | _ ->
        let entry,call = try assoc f functions with Failure _ ->
          failwith ("nc_plan: missing function "^name) in
        let actuals = map (fun t -> t,nc_plan functions t) (rev args) in
        let size = itlist (fun (_,(n,_)) k -> n+k) actuals 2 in
        size,(fun pc xs ->
          let return = pc+size in
          let rec push pc ys th = function
          | [] ->
              let jumped = nc_join th (nc_emit_jump pc ys entry) in
              nc_join jumped (SPECL (nc_ix return::nc_stack xs::args) call)
          | (a,(n,emit))::t ->
              push (pc+n) (a::ys) (nc_join th (emit pc ys)) t in
          push (pc+1) (nc_lit return::xs)
               (nc_emit_alu pc xs 4 0 0 0 return) actuals);;
