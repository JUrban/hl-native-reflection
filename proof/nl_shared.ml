(* In a group of related inequalities the cells usually change while
   their expression program stays the same. Keep a single loading proof
   with a variable tail and specialize that proof at each new position. *)
needs "../../proof/nl_many.ml";;

let nc_group_literals repeated =
  let cached = ref None in
  let program tm tail =
    if not(mem tm repeated) then nc_literals tm tail else
    let size,rule = match !cached with
      | Some(t,result) when t = tm -> result
      | _ ->
          let n,_,th = nc_literals tm `NUMERAL nc_tail` in
          cached := Some(tm,(n,th));
          n,th in
    let th = INST [rand tail,nc_tail] rule in
    size,lhand(rator(concl th)),th in
  let bits,_ = assoc 6 nc_lit_ops in
  let pair first second tm tail =
    let x,y = dest_binop `Cexp_pair` tm in
    let operand = vsubst [rand tail,nc_tail] bits in
    let nx,b,left = first x operand in
    let ny,a,right = second y b in
    nx+ny+1,a,nc_lit_combine 6 a b tail x y left right in
  let job = pair nc_literals (pair nc_literals program) in
  let rec jobs tm tail =
    if tm = `Cexp_num 0` then nc_literals tm tail else
    pair job jobs tm tail in
  jobs;;

let nc_shared_link records =
  let rec duplicates acc = function
    | [] -> acc
    | x::xs -> duplicates (if mem x xs then x::acc else acc) xs in
  let repeated = duplicates [] (map (fun (t,_,_) -> rand t) records) in
  if repeated = [] then nc_many_link records else
  nc_many_link_with (nc_literal_with (nc_group_literals repeated)) records;;
