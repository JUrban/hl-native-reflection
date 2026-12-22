(* Continue in the process that proved NC_THE_NONLINEAR_INEQUALITIES. *)
let nc_nl_audit =
  let prior = x86_log() in
  if length prior <> 5735 then failwith "nonlinear audit";
  fun () -> prior;;

needs "../../proof/kepler_compat.ml";;
nc_kepler_through "general/the_kepler_conjecture.hl";;
needs "../../proof/kepler_graph.ml";;
needs "../../proof/tame_native.ml";;
needs "../../proof/tame_large.ml";;
needs "../../proof/kepler_final.ml";;
needs "../../proof/kepler_audit.ml";;

let NC_GRAPH_CLASSIFICATION =
  let workers = int_of_string (Sys.getenv "NC_GRAPH_WORKERS") in
  nc_tg_replay_after (nc_nl_audit ()) nc_tg_large workers [0;1;2;3];;

needs "../../proof/kepler_close.ml";;
