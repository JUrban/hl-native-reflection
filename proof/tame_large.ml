needs "../../proof/tame_cases.ml";;
needs "../../proof/tame_pathjob.ml";;

(* The two programs yield identical conclusions for each job.
   Retry a refusal using a checked intermediate stack at each depth.
   A failed call cannot serve as a premise or increment the audit. *)
let nc_tg_large = function
  | (0 | 1) as p -> nc_tg_small p
  | 2 | 3 -> ["forest",nc_forest_program nc_plain_path 1024;
              "path",nc_forest_program nc_guess_path 1024]
  | _ -> failwith "nc_tg_large: case";;
