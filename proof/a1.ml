(* The complete stock-kernel interface. No native operator in this file. *)
needs "../../proof/bridge.ml";;
needs "../../proof/arithmetic.ml";;
needs "../../proof/search.ml";;
needs "../../proof/sum.ml";;
needs "../../proof/gcd_call.ml";;

let nc_a1_interface =
  [NC_OBSERVE_RUN; NC_PACK; NC_UNPACK;
   NC_COPY; NC_SUM; NC_SEARCH; NC_GCD; NC_ADD; NC_MUL];;

let nc_a1_check () =
  check_axioms();
  if List.exists (fun th -> hyp th <> [] || not (freesin [] (concl th)))
                 nc_a1_interface then failwith "open A1 theorem";;
