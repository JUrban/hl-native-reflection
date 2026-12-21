(* The unfiltered list selected in Flyspeck's good_list_archive.hl. *)
let () =
  let entries = Archive_data.Archive_all.tame_list in
  if List.length entries <> 19715 then failwith "unexpected number of graphs";
  let face vs = String.concat " " (List.map string_of_int vs) in
  List.iter (fun (_,_,g) -> print_endline (String.concat "," (List.map face g))) entries;;
