(* Compiled after the type declarations from the pinned lp_certificate.hl.
   Only read Marshal data from the trusted, fixed Git tree. *)
end
open Lp_certificate

let () =
  let roots : lp_certificate list = Marshal.from_channel stdin in
  (try ignore(input_char stdin); failwith "trailing bytes" with End_of_file -> ());
  let internal = ref 0 and leaves = ref 0 and infeasible = ref 0 and depth = ref 0
  and entries = ref 0 and peak = ref 0 and biggest = ref 0L and smallest = ref Int64.max_int
  and prec = Hashtbl.create 5 and splits = Hashtbl.create 10 in
  let incr_key tbl key =
    Hashtbl.replace tbl key (1 + Option.value ~default:0 (Hashtbl.find_opt tbl key)) in
  let rec visit d = function
    | Lp_split (s,children) ->
        incr internal; incr_key splits s.split_type;
        if children = [] then failwith "empty split";
        List.iter (visit (d+1)) children
    | Lp_terminal t ->
        incr leaves; depth := max d !depth;
        if t.infeasible then incr infeasible;
        incr_key prec (string_of_int t.precision);
        let before = !entries in
        let inspect (_,indices,weights) =
          List.iter2 (fun _ w ->
            incr entries; biggest := max w !biggest; smallest := min w !smallest)
            indices weights in
        List.iter (List.iter inspect) [t.constraints;t.target_variables;t.variable_bounds];
        peak := max !peak (!entries - before) in
  List.iter (fun c -> visit 0 c.root_case) roots;
  let counts tbl = Hashtbl.to_seq tbl |> List.of_seq |> List.sort compare
    |> List.map (fun (k,v) -> Printf.sprintf "%s=%d" k v) |> String.concat "," in
  Printf.printf "%d\t%d\t%d\t%d\t%d\t%d\t%d\t%Ld\t%Ld\t%s\t%s\n"
    (List.length roots) !internal !leaves !infeasible !depth !entries !peak
    !smallest !biggest (counts prec) (counts splits)
