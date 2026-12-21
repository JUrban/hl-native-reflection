(* One fixed inequality, six varying real intervals and a symbolic cell.
   A family can reuse this implication. Every instance still needs its
   own domain inclusion, certificate and equality to the source term. *)
needs "../../proof/nl_conclude.ml";;

let nc_box_terms tm =
  map (fun t ->
    let lo,p = dest_pair t in
    let x,hi = dest_pair p in x,(lo,hi)) (dest_list (lhand tm));;

(* The same first expansion as in the pinned nlsrc.ml. *)
let nc_box_expand =
    (REWRITE_CONV
       [TAUT `(P ==> Q) <=> (~P \/ Q)`;
        REAL_ARITH `~(a > b:real) <=> a <= b`;
        REAL_ARITH `~(a < b:real) <=> b <= a`;
        REAL_ARITH `~(a >= b:real) <=> a < b`;
        REAL_ARITH `~(a <= b:real) <=> b < a`]
     THENC
     Candle_cv_flyspeck_direct_source_compat.candle_direct_expand_ineq_case);;

let nc_box_rule sample =
  let vars = M_taylor.dest_vector sample.nl_variable_vector in
  if length vars <> 6 then failwith "nc_box_rule: dimension";
  let base = lhand(concl sample.nl_expansion) in
  let bounds = nc_box_terms base in
  if setify (map fst bounds) <> setify vars || length bounds <> 6
  then failwith "nc_box_rule: variables";
  let fresh _ = genvar `:real` in
  let xs = map fresh vars and zs = map fresh vars in
  let domain = zip vars (zip xs zs) in
  let triple (x,_) = let a,b = assoc x domain in mk_pair(a,mk_pair(x,b)) in
  let ranges = mk_list(map triple bounds,`:real#real#real`) in
  let target = mk_comb(mk_comb(rator(rator base),ranges),rand base) in
  let first = nc_box_expand target in
  let expansion = TRANS first (nl_saturate 8 (rand(concl first))) in
  let record = {sample with nl_target=target; nl_reconstruction=REFL target;
      nl_expansion=expansion; nl_converted=rand(concl expansion);
      nl_xx=Misc_vars.mk_real_list xs; nl_zz=Misc_vars.mk_real_list zs} in
  let c = genvar `:cval` in
  let subset = rand(concl(SPECL (c::xs @ zs) NL_DOM_SUBSET)) in
  let cell = {nl_cell_term=c; nl_cell_pnr=[]; nl_cell_subset=ASSUME subset} in
  let finish r d pass pads = nc_conclude r d (ADD_ASSUM subset pass) pads in
  let call,proof = nc_cell_claim finish record cell [] in
  let rule = DISCH subset proof in
  if hyp rule <> [] || not(aconv (rand(rand(concl rule))) target)
  then failwith "nc_box_rule: scope";
  fun goal ->
    let recover = Candle_cv_flyspeck_direct_source_compat.candle_direct_ineqm_conv goal in
    let actual = rand(concl recover) in
    let intervals = nc_box_terms actual in
    let lo,hi = unzip(map (fun v -> assoc v intervals) vars) in
    let inst = zip (lo @ hi) (xs @ zs) in
    if not(aconv (vsubst inst target) actual) then failwith "nc_box_rule: changed family";
    let inputs = {record with nl_xx=Misc_vars.mk_real_list lo;nl_zz=Misc_vars.mk_real_list hi} in
    let data = nl_make_cell 10 inputs in
    let th = MP (INST ((data.nl_cell_term,c)::inst) rule) data.nl_cell_subset in
    let result = DISCH (lhand(concl th)) (EQ_MP (SYM recover) (UNDISCH th)) in
    if hyp result <> [] || not(aconv (rand(concl result)) goal)
    then failwith "nc_box_rule: result";
    vsubst [data.nl_cell_term,c] call,result;;

(* Cache one rule at a time. The ordinary reconstruction still handles
   sources of a different shape. Neither route can change the goal. *)
let nc_route_boxes () =
  let cached = ref None in
  let boxes = ref 0 and short = ref 0 and regular = ref 0 in
  let ordinary s i =
    try
      let r = nc_short_statement s i in incr short; r
    with Failure _ ->
      let r = nc_v4_statement s i in incr regular; r in
  let statement s i =
    let rule = match !cached with
      | Some(name,r) when name = s.nl_source_id -> r
      | _ ->
          let rule = if length s.nl_cases < 8 then None else
            try Some(nc_box_rule (nl_record s i)) with Failure _ -> None in
          cached := Some(s.nl_source_id,rule);
          rule in
    match rule with
    | None -> ordinary s i
    | Some f ->
        try let r = f (List.nth s.nl_cases i) in incr boxes; r
        with Failure _ -> ordinary s i in
  let report () =
    Printf.printf "NC_BOX_COUNTS %d %d %d\n%!" !boxes !short !regular in
  statement,report;;
