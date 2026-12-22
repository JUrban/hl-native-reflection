(* Continue from the existing multivariate and Flyspeck compatibility
   layer, through a named file of the full build, including the LP section.
   The caller decides where to stop. No observations are permitted here. *)
needs "../../proof/nl_merge.ml";;

(* Direct and nested requests for adapted files use the same source. *)
needs "../kepler/ports.ml";;
let nc_fly_load name =
  let local = if String.starts_with ~prefix:"../" name
              then String.sub name 3 (String.length name - 3) else name in
  let path = "../kepler/" ^ local in
  if not (needb path) then failwith ("kepler: " ^ name);
  State_manager.neutralize_state ();;
let flyspeck_needs s =
  if List.mem s nc_fly_ports then nc_fly_load s else flyspeck_needs s;;
let needs s =
  if List.mem s nc_fly_ports then nc_fly_load s else needs s;;

let nc_kepler_through last =
  let seq = Build.build_sequence_full in
  let first = index "nonlinear/merge_ineq.hl" seq in
  let endpoint = index last seq in
  if endpoint <= first || endpoint > index "general/the_kepler_conjecture.hl" seq
  then failwith "kepler: bad endpoint";
  if Sys.getenv_opt "FLYSPECK_SERIALIZATION" <> None
  then failwith "kepler: unexpected serialization";
  set_x86_run false;
  check_axioms();
  let before = length (x86_log()) and original = axioms() in
  let check () =
    check_axioms();
    if axioms() <> original || length (x86_log()) <> before
    then failwith "kepler: axioms or audit changed" in
  let files = fst(chop_list (endpoint-first) (snd(chop_list (first+1) seq))) in
  let run s =
    let start = Unix.gettimeofday() in
    Printf.printf "NC_FLY_BEGIN %s\n%!" s;
    flyspeck_needs s;
    check();
    Printf.printf "NC_FLY_OK %s %.6f\n%!" s (Unix.gettimeofday() -. start) in
  do_list run files;
  Printf.printf "NC_FLY_THROUGH %s %d %d\n%!" last (length original) before;;
