needs "../../proof/nl_vectors.ml";;
(* s2n's list component named top would capture topology variables. *)
hide_constant "top";;
do_list (fun (n,t) -> if t = `:gpr` then hide_constant n) (constants());;
load_path := "../nl" :: !load_path;;
