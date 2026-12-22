(* The table, the case theorems and their join live in one HOL session. *)
needs "../../proof/tame_workers.ml";;
needs "../../proof/tame_original.ml";;
needs "../../proof/tame_all.ml";;

let nc_tg_input p =
  let base = "../tame/p" ^ string_of_int p in
  let def = if p = 0 then tri_archive else
    nc_tg_archive (el p ["";"quad_archive";"pent_archive";"hex_archive"])
                  (base ^ ".archive") in
  let jobs = nc_tg_jobs (base ^ ".parts") in
  def,nc_tg_inclusions def,jobs,Array.make (length jobs) (None:thm option);;

let nc_tg_solve_with programs workers table p (def,enlarge,jobs,results) =
  Printf.printf "NC_PARTS_BEGIN %d %d\n%!" p workers;
  let before = length (x86_log()) in
  let start = Unix.gettimeofday () in
  let pending = nc_tg_pending jobs results in
  let rec attempts todo = function
    | [] -> failwith "nc_tg_solve: missing program"
    | (label,build)::rest ->
        Printf.printf "NC_PART_METHOD %s %d\n%!" label (length todo);
        nc_tg_process_with ~retry:(rest <> []) build workers table results todo;
        if rest <> [] then
          let more = nc_tg_pending jobs results in
          if more <> [] then attempts more rest in
  attempts pending (programs p);
  let proved = nc_tg_results results in
  let arch = lhand(concl def) in
  let join = nc_tg_rejoin p arch enlarge in
  let classification = join jobs proved in
  let negative js ts =
    try ignore(join js ts); false with Failure _ -> true in
  if p = 0 && not(negative jobs (rev proved) && negative (tl jobs) (tl proved))
  then failwith "nc_tg_solve: bad join accepted";
  let target = rand(concl(SPECL [nc_ix p;arch] NC_CLASSIFY)) in
  if hyp classification <> [] || not(aconv (concl classification) target) ||
     length(x86_log()) <> before + length pending then failwith "nc_tg_solve: target";
  check_axioms();
  Printf.printf "NC_PARTS_OK %d %d %.6f\n%!" p (length jobs) (Unix.gettimeofday () -. start);
  classification;;

let nc_tg_small _ = ["walk",nc_job_program];;
let nc_tg_solve = nc_tg_solve_with nc_tg_small;;

(* The same final checks for a one-shot or interactive run. Keeping the
   current case's input alive lets an interactive caller retry only
   unproved jobs in this process after a monitor refusal. *)
let nc_tg_finish prior cases answers counts =
  let defs,proofs = unzip answers in
  let result = match cases with
    | [0;1;2;3] ->
        let classified = nc_tg_all defs proofs in
        let split = nc_tg_identify defs in
        let result = PURE_REWRITE_RULE[split] classified in
        let target = `!g. g IN PlaneGraphs /\ tame g
                       ==> ?y. MEM y nc_flyspeck_archive /\ iso_fgraph (fgraph g) y` in
        if not (aconv (concl result) target) then failwith "nc_tg_replay: final archive";
        print_endline "NC_ARCHIVE_OK";
        result
    | [_] -> hd proofs
    | _ -> failwith "nc_tg_replay: cases" in
  check_axioms();
  let n = 1 + itlist (+) counts 0 in
  if snd(chop_list n (x86_log())) != prior || hyp result <> []
  then failwith "nc_tg_replay: audit";
  Printf.printf "NC_GRAPH_REPLAY %d %d\n%!" (length cases) n;
  result;;

let nc_tg_replay_after prior programs workers cases =
  if x86_log() != prior then failwith "nc_tg_replay: prior observations";
  check_axioms();
  Fun.protect ~finally:(fun () -> set_x86_run false) (fun () ->
    set_x86_run true;
    let _,_,th = nc_table_program () in
    let table = MP th (nc_tame_observe "table" nc_table_program) in
    let solve p =
      let (def,_,jobs,_) as input = nc_tg_input p in
      let th = nc_tg_solve_with programs workers table p input in
      (def,th),length jobs in
    let answers,counts = unzip (map solve cases) in
    nc_tg_finish prior cases answers counts);;

(* Standalone replays require an empty audit on entry. *)
let nc_tg_replay_with programs = nc_tg_replay_after [] programs;;
let nc_tg_replay = nc_tg_replay_with nc_tg_small;;
