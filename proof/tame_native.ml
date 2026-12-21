needs "../../proof/vm_native.ml";;
needs "../../proof/tame_tab_program.ml";;
needs "../../proof/tame_zero.ml";;

let nc_tame_observe label program =
  let m,x,_ = program () in
  let t = Unix.gettimeofday () in
  let th = nc_vm_run m x [] in
  Printf.printf "NC_TAME_CALL %s %d %.6f\n%!" label m (Unix.gettimeofday () -. t);
  th;;

let nc_tame_zero () =
  check_axioms();
  let before = length (x86_runs()) in
  let _,_,table_link = nc_table_program () in
  let _,_,walk_link = nc_zero_program () in
  let table = MP table_link (nc_tame_observe "table" nc_table_program) in
  let result = MP (MP walk_link table) (nc_tame_observe "triangle" nc_zero_program) in
  let target = `!g. g IN planeGraphsP 0 /\ tame g
                      ==> ?y. MEM y tri_archive /\ iso_fgraph (fgraph g) y` in
  if hyp result <> [] || not (aconv (concl result) target) ||
     length (x86_runs()) <> before + 2 then failwith "nc_tame_zero";
  check_axioms();
  result;;
