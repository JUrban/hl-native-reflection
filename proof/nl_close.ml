(* The generated inequalities use free real variables. Quantify them
   after the join and recover the same source terms for the inventory. *)
let nc_close_joined th =
  if hyp th <> [] || not(is_conj(concl th)) then failwith "nc_close_joined: input";
  let before = length (x86_log()) in
  let vars = frees (concl th) in
  let result = GEN_ALL th in
  if hyp result <> [] || not (freesin [] (concl result)) ||
     type_vars_in_term (concl result) <> [] ||
     not(aconv (concl result) (list_mk_forall(vars,concl th))) ||
     not(aconv (concl (SPEC_ALL result)) (concl th)) ||
     length (x86_log()) <> before
  then failwith "nc_close_joined: scope";
  Printf.printf "NC_QUANTIFIED %d %d\n%!" (length vars) before;
  result;;
