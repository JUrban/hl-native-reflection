(* The final inference uses Flyspeck's theorem values, including the
   implication after the LP proof has discharged its premise. *)
needs "../../proof/kepler_import.ml";;

let nc_prove_kepler graphs nonlinear =
  let main = nc_kepler_exact "implication"
    `import_tame_classification /\ the_nonlinear_inequalities
     ==> the_kepler_conjecture`
    The_kepler_conjecture.tame_nonlinear_imp_kepler_conjecture in
  let result = MP main (CONJ graphs nonlinear) in
  nc_kepler_exact "closed conclusion" `the_kepler_conjecture` result;;

let nc_kepler_statement th =
  let expanded = EQ_MP The_main_statement.the_kepler_conjecture_def th in
  nc_kepler_exact "packing bound" nc_kepler_bound expanded;;
