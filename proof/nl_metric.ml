needs "../../proof/nl_space3.ml";;
(* CL names a closed set in the metric library. Hide register spellings. *)
do_list (fun (n,t) -> if is_type t && fst(dest_type t) = "component"
                     then hide_constant n) (constants());;
needs "Multivariate/metric.ml";;
