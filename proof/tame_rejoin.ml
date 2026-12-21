needs "../../proof/tame_job.ml";;

(* The plan selects the order of the proof steps. The equality checks
   in MP require the actual path and range in each child theorem. *)
let nc_tg_rejoin p arch enlarge jobs proofs =
  let seed = tg_seed_thm p and szs = rand(concl(tg_sizes_thm p)) in
  let root = nc_tg_stk p and pterm = nc_ix p in
  let rec group = function
    | [] -> failwith "nc_tg_rejoin: missing job"
    | ((q,branch,_,path,_,archive),th)::rest ->
        if q <> p || hyp th <> [] then failwith "nc_tg_rejoin: invalid job";
        if branch then
          let sub,rest = children path 0 rest in
          MP (SPEC arch th) sub,rest
        else
          let incl = enlarge (nc_job_arch archive) in
          MATCH_MP (MATCH_MP NC_GROUP_MONO incl) th,rest
  and children path i jobs =
    let n = match jobs with
      | ((_,_,_,(start,width)::parent,_,_),_)::_ when parent = path && i = start -> width
      | _ -> failwith "nc_tg_rejoin: bad range" in
    let th,rest = group jobs in
    if n = 0 then th,rest else
    let tail,rest = children path (i+n) rest in
    let join = SPECL [pterm;arch;nc_tg_path path;root;szs;nc_ix i;nc_ix n]
                     NC_PART_JOIN in
    let join = MP join (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl join)))) in
    let join = PURE_REWRITE_RULE[NUM_ADD_CONV(mk_comb(mk_comb(`(+):num->num->num`,
                                 nc_ix i),nc_ix n))] join in
    MP (MP join th) tail,rest in
  let result,rest = group (zip jobs proofs) in
  if rest <> [] then failwith "nc_tg_rejoin: trailing job";
  let reduced = REWRITE_RULE[x_part7;nc_group;ALL] result in
  let target = SPECL [pterm;arch] NC_CLASSIFY in
  MP (SUBS [seed] target) reduced;;

let nc_tg_triangle jobs proofs =
  let incl local =
    prove (list_mk_forall ([`y:(num list)list`],
        mk_imp (list_mk_comb (`MEM:(num list)list->((num list)list)list->bool`,
                              [`y:(num list)list`;local]),
                `MEM (y:(num list)list) tri_archive`)),
       REWRITE_TAC[tri_archive;MEM] THEN ITAUT_TAC) in
  let result = nc_tg_rejoin 0 `tri_archive` incl jobs proofs in
  if hyp result <> [] || not(aconv (concl result)
    `!g. g IN planeGraphsP 0 /\ tame g
         ==> ?y. MEM y tri_archive /\ iso_fgraph (fgraph g) y`)
  then failwith "nc_tg_triangle: target";
  result;;
