(* Validate a function equation, possibly recursive, by induction on the
   fuel available at entry. Earlier functions supply their proved summaries.
   No unfolding of their implementations is needed in the caller. *)
needs "../../proof/vm_expr.ml";;

let nc_compile_with plan (pc,library) eq =
  let equation = SPEC_ALL eq in
  if hyp equation <> [] then failwith "nc_compile: equation hypotheses";
  let lhs,body = dest_eq(concl equation) in
  let f,args = strip_comb lhs in
  if not (is_const f && forall is_var args && setify args = setify (frees lhs)
          && length args = length (setify args) && subset (frees body) args)
  then failwith "nc_compile: use a closed equation with distinct parameters";
  if can (assoc f) library then failwith "nc_compile: duplicate function";
  let ret = genvar `:num` in
  let vars = ret::nc_rest::args in
  let xs = args @ [mk_comb(nc_cv,ret)] in
  let initial = nc_stack xs and final = nc_stack [lhs] in
  let spec = list_mk_comb (`nc_block`,
    [nc_pr;nc_time;nc_ix pc;initial;ret;final]) in
  let ih = list_mk_forall(vars,spec) in
  let calls = map (fun (c,(pos,th)) -> c,(pos,SPEC nc_time (ASSUME (concl th))))
                  library in
  let size,emit = plan ((f,(pc,ASSUME ih))::calls) body in
  let block = emit (pc+1) xs in
  let last = nc_emit_return (pc+1+size) (body::xs) (length xs) ret in
  let result = nc_push_corollary (nc_join block last) (SYM equation) in
  let enter = SPECL [nc_pr;nc_time;nc_ix pc;initial;ret;final] NC_BLOCK_ENTER in
  let enter = CONV_RULE (LAND_CONV (DEPTH_CONV NUM_SUC_CONV)) enter in
  let entry = ASSUME(lhand(lhand(concl enter))) in
  let step = GEN nc_time (DISCH ih (GENL vars (MP enter (CONJ entry result)))) in
  let base = GENL vars (SPECL [nc_pr;nc_ix pc;initial;ret;final] NC_BLOCK_ZERO) in
  let ind = BETA_RULE (ISPEC (mk_abs(nc_time,ih)) num_INDUCTION) in
  let th = MP ind (CONJ base step) in
  pc+size+2,(f,(pc,th))::library;;

let nc_compile_one = nc_compile_with nc_plan;;

(* Introduce each used function proof only once, after all callers. *)
let nc_link library th =
  itlist (fun (_,(pc,proof)) th ->
    if exists (aconv (concl proof)) (hyp th)
    then PROVE_HYP proof th else th)
    (rev library) th;;

let nc_compile start equations =
  rev_itlist (fun eq state -> nc_compile_one state eq)
    equations (start,[]);;
