(* The VM can read either operand in place and pop several temporaries
   in the same instruction. Keep the original plans as timing controls.
   As in nc_plan, every instruction must produce a matching block proof. *)
needs "../../proof/vm_compile.ml";;

let nc_direct_plan functions =
  let rec plan drop tm =
    if is_var tm then
      1,(fun pc xs -> nc_emit_alu pc xs 5 (index tm xs) 0 drop 0)
    else if is_let tm then
      let bindings,body = dest_let tm in
      let v,rhs = hd bindings in
      if length bindings <> 1 || not(is_var v) then failwith "nc_direct_plan: let";
      let x = genvar `:cval` in
      let nr,er = plan 0 rhs and nb,eb = plan (drop+1) (vsubst [x,v] body) in
      nr+nb,(fun pc xs ->
        let th = nc_join (er pc xs) (INST [rhs,x] (eb (pc+nr) (x::xs))) in
        nc_push_corollary th (SYM (let_CONV tm)))
    else
      let f,args = strip_comb tm in
      let name = fst(dest_const f) in
      match name,args with
      | "Cexp_num",[a] ->
          let n = dest_numeral a in
          if n </ Num.num_of_int (1 lsl 32) then
            1,(fun pc xs -> nc_emit_alu pc xs 4 0 0 drop (Num.int_of_num n))
          else
            let small,eq = nc_expand_number n in
            let size,emit = plan drop small in
            size,(fun pc xs -> nc_push_corollary (emit pc xs) eq)
      | "Cexp_if",[a;x;y] ->
          let na,ea = plan 0 a and nx,ex = plan drop x and ny,ey = plan drop y in
          na+nx+ny+2,(fun pc xs ->
            let start = pc+na+1 and last = snd(chop_list drop xs) in
            let alt = start+nx+1 in
            let finish = alt+ny in
            let left = nc_join (ex start xs) (nc_emit_jump (start+nx) (x::last) finish) in
            nc_join (ea pc xs) (nc_emit_branch_to (start-1) xs last alt a finish x y
                                  left (ey alt xs)))
      | _,[a] when can (assoc name) nc_primops ->
          let op = assoc name nc_primops in
          if is_var a then
            1,(fun pc xs -> nc_emit_alu pc xs op (index a xs) 0 drop 0)
          else
            let n,emit = plan 0 a in
            n+1,(fun pc xs ->
              nc_join (emit pc xs) (nc_emit_alu (pc+n) (a::xs) op 0 0 (drop+1) 0))
      | _,[a;b] when can (assoc name) nc_primops ->
          let op = assoc name nc_primops in
          (match is_var a,is_var b with
          | true,true ->
              1,(fun pc xs -> nc_emit_alu pc xs op (index a xs) (index b xs) drop 0)
          | true,false ->
              let n,emit = plan 0 b in
              n+1,(fun pc xs -> nc_join (emit pc xs)
                (nc_emit_alu (pc+n) (b::xs) op (1+index a xs) 0 (drop+1) 0))
          | false,true ->
              let n,emit = plan 0 a in
              n+1,(fun pc xs -> nc_join (emit pc xs)
                (nc_emit_alu (pc+n) (a::xs) op 0 (1+index b xs) (drop+1) 0))
          | false,false ->
              let na,ea = plan 0 a and nb,eb = plan 0 b in
              na+nb+1,(fun pc xs ->
                let th = nc_join (eb pc xs) (ea (pc+nb) (b::xs)) in
                nc_join th (nc_emit_alu (pc+nb+na) (a::b::xs) op 0 1 (drop+2) 0)))
      | _ ->
          let entry,call = assoc f functions in
          let actuals = map (fun t -> t,plan 0 t) (rev args) in
          let size = itlist (fun (_,(n,_)) k -> n+k) actuals 2 in
          size+(if drop = 0 then 0 else 1),(fun pc xs ->
            let return = pc+size in
            let rec push pc ys th = function
            | [] ->
                let jumped = nc_join th (nc_emit_jump pc ys entry) in
                let result = nc_join jumped (SPECL (nc_ix return::nc_stack xs::args) call) in
                if drop = 0 then result else
                nc_join result (nc_emit_alu return (tm::xs) 5 0 0 (drop+1) 0)
            | (a,(n,emit))::t ->
                push (pc+n) (a::ys) (nc_join th (emit pc ys)) t in
            push (pc+1) (nc_lit return::xs)
                 (nc_emit_alu pc xs 4 0 0 0 return) actuals) in
  plan 0;;

let nc_compile_direct = nc_compile_with nc_direct_plan;;
