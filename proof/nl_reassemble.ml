(* Go from one HOL theorem to Flyspeck's prepared inequalities. The
   table suggests a permutation only. Check each HOL term when used.
   Based on Flyspeck's break_case_exec.hl and the Candle project's
   nl-fleet-v4/onesess/ks_step3.ml. There is no import fallback. *)

let nc_case_table th =
  if hyp th <> [] || not (freesin [] (concl th)) then failwith "open input";
  let cases = Hashtbl.create 24000 in
  let rec split t rest =
    if is_conj (concl t) then
      let l,r = CONJ_PAIR t in split l (split r rest)
    else t :: rest in
  let proofs = split (SPEC_ALL th) [] in
  let f = Stdlib.open_in "../corpus.tsv" in
  let rec read acc =
    match input_line f with
    | line ->
        (match String.split_on_char '\t' line with
        | _::s::i::_::_::_::route::_ ->
            read ((route,(s,int_of_string i))::acc)
        | _ -> failwith "case table")
    | exception End_of_file -> List.rev acc in
  let rows = Fun.protect ~finally:(fun () -> close_in f)
    (fun () -> ignore(input_line f); read []) in
  let by_route route = map snd (filter (fun (r,_) -> r = route) rows) in
  if length rows <> 23242 || map snd rows <> Break_case_exec.all_parameters
  then failwith "case parameters";
  let names = flat (map by_route ["v4";"legacy";"v4arc";"v4sharp"]) in
  List.iter2 (fun key t ->
    if Hashtbl.mem cases key then failwith "duplicate case";
    Hashtbl.add cases key t) names proofs;
  if Hashtbl.length cases <> 23242 then failwith "missing cases";
  cases;;

let nc_reconstruct_one stored s =
  let open Break_case_exec in
  let t = get_ineq s in
  let _,prepare,nd = get_case s in
  let gt = if nd s then mk_imp(`delta_ineq_v6:bool`,t) else t in
  let tree = get_iarg s in
  let seen = ref 0 in
  let leaf i tm =
    if i <> !seen then failwith ("repeated leaf "^s);
    incr seen;
    let th = Hashtbl.find stored (s,i) in
    if hyp th <> [] || not (aconv (concl th) tm) then
      failwith ("wrong leaf "^s^" "^string_of_int i);
    th in
  let close gl =
    let tm = snd gl in
    let leaves = List.mapi leaf (mk_case_list tm tree) in
    let raw = itlist PROVE_HYP leaves (prove_iargs_cases tm tree) in
    let result = REWRITE_RULE
      [LENGTH; LENGTH_bisect_left; LENGTH_bisect_right; LENGTH_frac_left;
       LENGTH_frac_right] (DISCH_ALL raw) in
    ACCEPT_TAC result gl in
  let th = TAC_PROOF (([],gt),prepare s THEN close) in
  if !seen <> count_iargs s then failwith ("leaf count "^s);
  if hyp th <> [] || not (aconv (concl th) gt) then failwith ("goal "^s);
  th;;

let nc_reconstruct_sources stored =
  let completed = Hashtbl.create 820 in
  List.iteri (fun i s ->
    let t = nc_reconstruct_one stored s in
    Hashtbl.add completed s t;
    Printf.printf "NC_PREP %d %s\n%!" i s)
    Break_case_exec.all_idv;
  if Hashtbl.length completed <> 812 then failwith "source count";
  completed;;
