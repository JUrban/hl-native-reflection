needs "../../proof/nl_bundle.ml";;

(* Build a single implication to a conjunction of source statements.
   No choice of split or endpoint lets a different record take its place. *)
let nc_split_link lemma encode link records =
  if records = [] then failwith "nc_split_link: empty list";
  let split = SPEC_ALL lemma and vars = fst(strip_forall(concl lemma)) in
  let step (call,statement,tokens) (rest,proofs) =
    let n = nc_lit (length tokens) in
    let a,b = rand(rator call),rand call in
    let th = INST (zip [n;a;b;rest] vars) split in
    let cons = nl_cv_pair (nl_cv_pair n (encode a b)) rest in
    cons,(th,statement)::proofs in
  let jobs,proofs = itlist step records (nc_lit 0,[]) in
  let m,x,exec = link jobs in
  let rec finish acc th = function
    | [] -> end_itlist CONJ (rev acc)
    | (link,statement)::tail ->
        let this,more = CONJ_PAIR(MP link th) in
        finish (MP statement this::acc) more tail in
  let result = DISCH (lhand(concl exec)) (finish [] (UNDISCH exec) proofs) in
  let expected = end_itlist (fun a b -> mk_conj(a,b))
                  (map (fun (_,th,_) -> rand(concl th)) records) in
  if hyp result <> [] || not(aconv (rand(concl result)) expected)
  then failwith "nc_split_link: statement";
  m,x,result,flat (map (fun (_,_,ts) -> ts) records);;
