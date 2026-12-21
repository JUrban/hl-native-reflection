needs "../../proof/tame_tabcheck.ml";;

let nc_table_program =
  let m,p,th = time nc_table_link () in
  if hyp th <> [] then failwith "nc_table_program: open";
  Printf.printf "NC_TABCHECK %d\n%!" m;
  fun () -> m,p,th;;
