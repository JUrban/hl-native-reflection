(* Untrusted advice only. Evaluate the child generator on small natural
   numbers to suggest one intermediate stack per level. The checked
   program independently regenerates and compares every one of them. *)
needs "../../proof/tame_parts.ml";;

type nc_guess = Gnum of int | Gpair of nc_guess * nc_guess;;

let nc_guess_path =
  let zero = Gnum 0 and one = Gnum 1 in
  let boolean b = if b then one else zero in
  let number = function Gnum i -> i | _ -> failwith "nc_guess: number" in
  let rec literal = function
    | Gnum i -> nc_lit i
    | Gpair(a,b) -> nc_tg_pair (literal a) (literal b) in
  let table = Hashtbl.create 150 in
  let rec compile vars tm =
    let sub = compile vars in
    if is_var tm then
      let i = index tm vars in (fun vs -> List.nth vs i)
    else if is_let tm then
      let bindings,body = dest_let tm in
      let x,rhs = hd bindings in
      if length bindings <> 1 then failwith "nc_guess: let";
      let get = sub rhs and rest = compile (x::vars) body in
      (fun vs -> rest(get vs::vs))
    else
      let f,args = strip_comb tm in
      let unary g x = let a = sub x in fun vs -> g (a vs) in
      let binary g x y =
        let a = sub x and b = sub y in fun vs -> g (a vs) (b vs) in
      let arith op = binary (fun a b -> Gnum(op (number a) (number b))) in
      match fst(dest_const f),args with
      | "Cexp_num",[a] ->
          let c = Gnum(Num.int_of_num(dest_numeral a)) in (fun _ -> c)
      | "Cexp_if",[a;b;c] ->
          let tst = sub a and yes = sub b and no = sub c in
          (fun vs -> if number(tst vs) <> 0 then yes vs else no vs)
      | "Cexp_ispair",[a] -> unary (function Gpair _ -> one | _ -> zero) a
      | "Cexp_fst",[a] -> unary (function Gpair(x,_) -> x | _ -> zero) a
      | "Cexp_snd",[a] -> unary (function Gpair(_,x) -> x | _ -> zero) a
      | "Cexp_pair",[a;b] -> binary (fun x y -> Gpair(x,y)) a b
      | "Cexp_eq",[a;b] -> binary (fun x y -> boolean(x = y)) a b
      | "Cexp_less",[a;b] -> binary (fun x y -> boolean(number x < number y)) a b
      | "Cexp_add",[a;b] -> arith (+) a b
      | "Cexp_sub",[a;b] -> arith (fun x y -> max 0 (x-y)) a b
      | "Cexp_mul",[a;b] -> arith ( * ) a b
      | "Cexp_div",[a;b] -> arith (/) a b
      | "Cexp_mod",[a;b] -> arith (mod) a b
      | _ ->
          let call = Hashtbl.find table f and params = List.map sub args in
          (fun vs -> !call (List.map (fun p -> p vs) params)) in
  let add th =
    let lhs,rhs = dest_eq(concl(SPEC_ALL th)) in
    let f,args = strip_comb lhs in
    let slot = ref (fun _ -> failwith "nc_guess: uninitialized") in
    Hashtbl.add table f slot;
    slot := compile args rhs in
  do_list add (rev !tg_eqs);
  let edge = !(Hashtbl.find table `c_part7`) in
  let history = Hashtbl.create 60 in
  let rec stages path root szs =
    let key = path,root,szs in
    try Hashtbl.find history key with Not_found ->
      let stack,prior = match path with
      | Gnum _ -> root,zero
      | Gpair(h,t) ->
          let prev,l = stages t root szs in
          edge [Gpair(h,zero);prev;szs],l in
      let r = stack,Gpair(stack,prior) in
      Hashtbl.add history key r; r in
  fun path root szs ->
    let read x = compile [] x [] in
    literal(snd(stages (read path) (read root) (read szs)));;
