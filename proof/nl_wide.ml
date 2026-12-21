(* The reciprocal can take a denominator above 2^64. Only change its
   equation, keeping the 987 interpreter bytes and V4 semantics fixed. *)
needs "../../proof/vm_divrem.ml";;
needs "../../proof/nl_fast.ml";;

let nc_wide_jets () =
  let is_recip eq = fst(strip_comb(lhand(concl eq))) = `nl_binvpos` in
  let pos,_ = assoc `nl_binvpos` (snd nc_jets) in
  let earlier = filter (fun (_,(i,_)) -> i < pos) (snd nc_jets) in
  let rec remaining = function
  | [] -> failwith "nc_wide_jets"
  | h::t when is_recip h ->
      SPEC_ALL NC_DIVREM_STEP :: REWRITE_RULE[NC_DIVREM_FST] h :: t
  | _::t -> remaining t in
  time (rev_itlist (fun eq state -> nc_compile_one state eq) (remaining nc_jet_eqs)) (pos,earlier);;

let nc_wide_template =
  let p = time nc_template (time nc_prefix (nc_wide_jets ())) in fun () -> p;;

let nc_wide_link src index =
  let call,statement = nc_v4_statement src index in
  let size,x,exec = nc_literal_instance (nc_wide_template ()) call in
  let result = DISCH (lhand(concl exec)) (MP statement (UNDISCH exec)) in
  if hyp result <> [] then failwith "nc_wide_link: unresolved premise";
  size,x,result;;
