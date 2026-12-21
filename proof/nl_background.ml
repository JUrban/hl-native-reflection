(* The register spelling % is a parser alias. %% is an actual x86 address
   constructor. Give matrix scaling a fresh internal name in the joint theory.
   Keep the same printed notation and unchanged upstream vector proofs. *)
needs "../../proof/contract.ml";;
remove_interface "%";;
override_interface ("%%",mk_var("nc_matrix_cmul",`:real->real^N^M->real^N^M`));;
needs "Library/matroids.ml";;
needs "Multivariate/misc.ml";;
