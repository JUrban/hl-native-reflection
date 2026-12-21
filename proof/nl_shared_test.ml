(* Compare two HOL derivations of the very same program implication.
   No observation enters this test. *)
needs "../../proof/nl_native.ml";;
needs "../../proof/nl_shared.ml";;

let nc_compare_loaders () =
  let group name =
    let read src id index tokens acc =
      let call,th = nc_v4_statement src index in (call,th,tokens)::acc in
    let records = nc_fold_jobs read ("../many-"^name^".tsv") in
    let progs = map (fun (t,_,_) -> rand t) records in
    let price link =
      let t = Sys.time() in
      let result = link records in
      result,Sys.time() -. t in
    let trial i =
      let ((m,x,th,ts),a),((n,y,other,us),b) =
        if i mod 2 = 0 then
          let one = price nc_many_link in one,price nc_shared_link
        else
          let two = price nc_shared_link in price nc_many_link,two in
      if m <> n || not(aconv x y) || ts <> us || hyp th <> [] || hyp other <> [] ||
         not(aconv (concl th) (concl other)) then failwith "nc_compare_loaders";
      Printf.printf "NC_LOADERS %s %d %d %d %.6f %.6f\n%!"
        name i m (length(setify progs)) a b in
    if length records <> 8 then failwith "group size";
    ignore(nc_many_link records);
    do_list trial [0;1;2;3] in
  let before = length(x86_log()) in
  check_axioms();
  do_list group ["single";"family"];
  check_axioms();
  if length(x86_log()) <> before then failwith "nc_compare_loaders: observation";
  print_endline "NC_LOADERS_OK";;
