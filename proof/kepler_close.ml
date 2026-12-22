(* Close the actual Flyspeck implication with the two theorem values
   constructed here, then check the conclusion and this process's audit. *)
let NC_IMPORT_TAME = nc_import_classification NC_GRAPH_CLASSIFICATION;;
let NC_KEPLER = nc_prove_kepler NC_IMPORT_TAME NC_THE_NONLINEAR_INEQUALITIES;;
let NC_KEPLER_BOUND = nc_kepler_statement NC_KEPLER;;

let () =
  nc_vm_audit "../kepler/full.audit" (nc_nl_audit ());
  if length(x86_log()) <> 21725 || length(axioms()) <> 3
  then failwith "final Kepler audit";
  check_axioms();
  let report (label,t) =
    if hyp t <> [] || frees(concl t) <> [] then failwith ("open "^label);
    Printf.printf "NC_CLOSED %s %d %d\n%!" label (length(hyp t))
      (length(frees(concl t))) in
  do_list report ["nonlinear", NC_THE_NONLINEAR_INEQUALITIES;
    "LP",Linear_programming_results.linear_programming_results_th;
    "classification",NC_IMPORT_TAME; "Kepler",NC_KEPLER; "expanded",NC_KEPLER_BOUND];
  do_list (fun t -> print_thm t; print_newline()) (axioms());
  Printf.printf "NC_FINAL_OK %d %d\n%!" (length(axioms())) (length(x86_log()));
  print_thm NC_KEPLER_BOUND; print_newline();
  print_thm NC_KEPLER; print_newline();
  print_endline "NC_KEPLER_OK 3 5735 15990";;
