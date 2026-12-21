(* The static encoder type determines the conversions on all descendants.
   Specialize the list and product rules once per type and build equality
   proofs by congruence. Cache the small numeral terms and constructors. *)
needs "../../proof/tame_partcode.ml";;

let NC_JOB_SUCCESS = prove
 (`!a b c d e f g.
    (?tok. nc_part_fn tok (Cexp_pair a (Cexp_pair b (Cexp_pair c d)))
                         (Cexp_pair e (Cexp_pair f g)) = Cexp_num 1)
    ==> c_checkpart7 a b c d e f g = Cexp_num 1`,
  REWRITE_TAC[nc_part_fn;cexp_fst_def;cexp_snd_def;EXISTS_SIMP]);;

let nc_job_success =
  let vars = fst(strip_forall(concl NC_JOB_SUCCESS))
  and rule = SPEC_ALL NC_JOB_SUCCESS in
  fun args -> INST (zip args vars) rule;;

let nc_job_cons ty =
  let cons = mk_binop (mk_const("CONS",[ty,aty])) and nil = mk_const("NIL",[ty,aty]) in
  fun l -> itlist cons l nil;;

let nc_job_list =
  let nums = Array.init 512 mk_small_numeral and build = nc_job_cons `:num` in
  fun l -> build(map (fun i -> if 0 <= i && i < 512 then nums.(i)
                                else mk_small_numeral i) l);;
let nc_job_arch =
  let graph = nc_job_cons `:num list` and graphs = nc_job_cons `:(num list)list` in
  fun l -> graphs (map (fun g -> graph (map nc_job_list g)) l);;
let nc_job_hints =
  let pair = mk_binop `(,):num->(num list)->num#(num list)`
  and flat = nc_job_cons `:num#(num list)` in
  fun hints -> flat (map (fun (k,ph) -> pair (nc_ix k) (nc_job_list ph)) hints);;

let nc_job_encoder refinement =
  let pair = REFL `Cexp_pair` in
  let combine l r = MK_COMB(MK_COMB(pair,l),r) in
  let bool = CONJ_PAIR P_BOOL in
  let rec specialize f = match strip_comb f with
    | c,[] when c = `en_bool` ->
        (fun x -> if x = `T` then fst bool else snd bool)
    | c,[] when c = `Cexp_num` ->
        let nums = Hashtbl.create 32 in
        (fun x -> try Hashtbl.find nums x with Not_found ->
           let th = REFL(mk_comb(c,x)) in Hashtbl.add nums x th; th)
    | c,[e] when fst(dest_const c) = "en_list" ->
        let step = specialize e in
        let nil = ISPEC e (CONJUNCT1 P_LIST)
        and cons = SPEC_ALL (ISPEC e (CONJUNCT2 P_LIST)) in
        let x,xs = dest_cons(rand(lhand(concl cons))) in
        let rec run l =
          if is_const l then nil else
          let h,t = dest_cons l in
          TRANS (INST [h,x;t,xs] cons) (combine (step h) (run t)) in
        run
    | c,[e;g] when fst(dest_const c) = "en_prod" ->
        let left = specialize e and right = specialize g in
        let th = SPEC_ALL (ISPECL [e;g] P_PAIR) in
        let x,y = dest_pair(rand(lhand(concl th))) in
        (fun p -> let a,b = dest_pair p in
          TRANS (INST [a,x;b,y] th) (combine (left a) (right b)))
    | _ -> failwith "nc_data_encoder: unknown type" in
  let top,params = strip_comb(lhand(snd(strip_forall(concl refinement)))) in
  let convs = map (specialize o rator) params in
  fun tm ->
    let _,args = strip_comb tm in
    let eqs = map2 (fun conv x -> conv (rand x)) convs args in
    rev_itlist (fun eq th -> MK_COMB(th,eq)) eqs (REFL top);;


let nc_data_encoder = nc_job_encoder r_checkpart7;;
