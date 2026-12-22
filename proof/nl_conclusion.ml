(* The serialization-free fragments are selected by scripts/nl_reassemble.py
   from the same Flyspeck tree as the case generator. *)
needs "../../proof/nl_reassemble.ml";;
needs "../nl/nc_prepared.ml";;
needs "../nl/nc_groups.ml";;
needs "../nl/nc_group_imp.ml";;
needs "../nl/nc_unsplit.ml";;

(* A theorem at the correct index still has to prove the requested term. *)
let nc_bad_leaf_test stored =
  let table = Hashtbl.copy stored in
  let s = "prep-8631418063" in
  Hashtbl.replace table (s,0) TRUTH;
  let rejected =
    try ignore(nc_reconstruct_one table s); false
    with Failure msg when msg = "wrong leaf "^s^" 0" -> true in
  if not rejected then failwith "wrong leaf control";
  print_endline "NC_REJECTED_WRONG_LEAF";;

let nc_reassemble th =
  set_x86_run false;
  check_axioms();
  let before = length (x86_log()) in
  let cases = nc_case_table th in
  nc_bad_leaf_test cases;
  let stored = nc_reconstruct_sources cases in
  let prepared = nc_prepared stored in
  let unsplit = PROVE_HYP prepared Nc_unsplit.prepared_nonlinear_imp_nonlinear in
  let result = MP Nc_group_imp.nonlinear_imp_the_nonlinear_inequalities unsplit in
  let target = mk_const("the_nonlinear_inequalities",[]) in
  if hyp result <> [] || concl result <> target ||
     before <> length (x86_log()) then failwith "nonlinear conclusion";
  check_axioms();
  Printf.printf "NC_NONLINEAR_OK %d %d %d %d %d\n%!"
    (Hashtbl.length cases) (Hashtbl.length stored)
    (length Nc_unsplit.exec_results) (length (axioms())) before;
  result;;
