needs "../../proof/tame_cases.ml";;
needs "../../proof/tame_pathjob.ml";;

(* The two programs yield identical conclusions for each job.
   Retry a refusal using a checked intermediate stack at each depth.
   A failed call cannot serve as a premise or increment the audit. *)
let nc_tg_large = function
  | (0 | 1) as p -> nc_tg_small p
  | (2 | 3) as p ->
      let depth = if p = 2 then 512 else 1024 in
      ["forest",nc_forest_program nc_plain_path depth;
       "path",nc_forest_program nc_guess_path depth]
  | _ -> failwith "nc_tg_large: case";;
