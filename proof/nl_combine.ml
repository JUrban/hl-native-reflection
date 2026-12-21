(* The ordinary cases are in record order. Append each exceptional
   family in its own record order. Keep the 51 source-only proofs
   outside the scope of the native switch. *)
needs "../../proof/nl_pipeline.ml";;
needs "../../proof/nl_extra.ml";;

let nc_join_remaining main =
  let before = length(x86_log()) in
  if hyp main <> [] then failwith "nc_join_remaining: ordinary hypotheses";
  check_axioms();
  set_x86_run false;
  let start = Unix.gettimeofday () in
  let legacy = nc_aux_run "../legacy.tsv" in
  if length(x86_log()) <> before then failwith "legacy observations";
  let arc,sharp = Fun.protect ~finally:(fun () -> set_x86_run false) (fun () ->
    set_x86_run true;
    let a = nc_aux_run "../v4arc.tsv" in
    a,nc_aux_run "../v4sharp.tsv") in
  let families = [legacy;arc;sharp] in
  if map length families <> [51;4;5] || length(x86_log()) <> before + 22
  then failwith "nc_join_remaining: audit or record count";
  let both a b = mk_conj(a,b) in
  let goal = nc_join_tree both (concl main :: map (nc_join_tree both o map concl) families) in
  let result = nc_join_tree CONJ (main :: map (nc_join_tree CONJ) families) in
  check_axioms();
  if hyp result <> [] || not(aconv (concl result) goal)
  then failwith "nc_join_remaining: final conclusion";
  Printf.printf "NC_COMBINE_OK 60 22 %.6f\n%!" (Unix.gettimeofday () -. start);
  result;;
