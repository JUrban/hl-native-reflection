(* Ordinary HOL definitions and proofs. No evaluator is installed. *)
needs "../../proof/contract.ml";;
needs "../nl/nc_cval.ml";;
(* Names used for local bounds, such as al and bp, are x86 registers. *)
do_list (fun (n,t) -> if t = `:gpr` then hide_constant n) (constants());;
prioritize_real();;
needs "../nl/nl0.ml";;
needs "../nl/nl1.ml";;
needs "../nl/nl1b.ml";;
