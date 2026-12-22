(* Probe only. Start immediately after verify_all.hl and leave its
   result, the nonlinear inequalities and all four graph cases explicit. *)
let () =
  let seq = Build.build_sequence_full in
  let lp = index "tame/linear_programming_results.hl" seq in
  let last = index "general/audit_formal_proof.hl" seq in
  let files = fst(chop_list (last-lp) (snd(chop_list (lp+1) seq))) in
  set_x86_run false;
  let run file =
    Printf.printf "NC_GEOM_BEGIN %s\n%!" file;
    flyspeck_needs file;
    check_axioms();
    if x86_log() <> [] then failwith "geometry observation" in
  do_list run files;;

(* The original last file up to the implication with three premises. *)
needs "../kepler/archive_reduction.ml";;
State_manager.neutralize_state();;
needs "../../proof/kepler_graph.ml";;
needs "../../proof/kepler_import.ml";;

let NC_KEPLER_REDUCTION =
  let read p = nc_tg_archive (el p ["";"quad_archive";"pent_archive";"hex_archive"])
    ("../tame/p" ^ string_of_int p ^ ".archive") in
  let defs = tri_archive :: map read [1;2;3] in
  let cases = PURE_REWRITE_RULE[nc_tg_identify defs]
    (SPECL (map (lhand o concl) defs) NC_ALL_TAME) in
  let input = The_kepler_conjecture.kepler_conjecture_with_assumptions_and_archive in
  let rest = `linear_programming_results /\ the_nonlinear_inequalities` in
  let rec apply th =
    if is_imp (concl th) then DISCH (lhand (concl th)) (apply (UNDISCH th)) else
    let graphs = EQ_MP (SYM NC_IMPORT_CLASSIFICATION_EQ) th in
    DISCH rest (MP input (CONJ graphs (ASSUME rest))) in
  let reduced = apply cases in
  let expanded = PURE_REWRITE_RULE[The_main_statement.the_kepler_conjecture_def] reduced in
  if hyp reduced <> [] || funpow 5 rand (concl reduced) <> `the_kepler_conjecture` ||
     not (aconv (funpow 5 rand (concl expanded)) nc_kepler_bound)
  then failwith "Kepler reduction";
  reduced;;
