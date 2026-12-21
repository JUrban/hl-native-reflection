needs "../../proof/nl_bundle.ml";;

let nc_many_template =
  let eqs = map SPEC_ALL [NC_TAKE_CODE;NC_DROP_CODE;NC_MANY_CODE;nc_many_fn] in
  let code = rev_itlist (fun eq state -> nc_compile_direct state eq)
                eqs (nc_direct_jets ()) in
  let p = time nc_template (time nc_prefix code) in fun () -> p;;

(* Build a single implication to a conjunction of source statements.
   No choice of split or endpoint lets a different record take its place. *)
let nc_many_link_with instantiate records =
  if records = [] then failwith "nc_many_link: empty list";
  let split = SPEC_ALL NC_MANY_SPLIT and vars = fst(strip_forall(concl NC_MANY_SPLIT)) in
  let step (call,statement,tokens) (rest,proofs) =
    let n = nc_lit (length tokens) in
    let a,b = rand(rator call),rand call in
    let th = INST (zip [n;a;b;rest] vars) split in
    let cons = nl_cv_pair (nl_cv_pair n (nl_cv_pair a b)) rest in
    cons,(th,statement)::proofs in
  let jobs,proofs = itlist step records (nc_lit 0,[]) in
  let call = list_mk_comb (`nc_many_fn`,[`tokens:cval`;jobs;nc_lit 0]) in
  let m,x,exec = instantiate (nc_many_template ()) call in
  let rec finish acc th = function
    | [] -> end_itlist CONJ (rev acc)
    | (link,statement)::tail ->
        let this,more = CONJ_PAIR(MP link th) in
        finish (MP statement this::acc) more tail in
  let result = DISCH (lhand(concl exec)) (finish [] (UNDISCH exec) proofs) in
  let expected = end_itlist (fun a b -> mk_conj(a,b))
                  (map (fun (_,th,_) -> rand(concl th)) records) in
  if hyp result <> [] || not(aconv (rand(concl result)) expected)
  then failwith "nc_many_link: statement";
  m,x,result,flat (map (fun (_,_,ts) -> ts) records);;

let nc_many_link records = nc_many_link_with nc_literal_instance records;;
