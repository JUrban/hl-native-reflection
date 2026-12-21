needs "../../proof/nl_special.ml";;
needs "../nl/nlsharp1.ml";;
needs "../nl/nlsharp3.ml";;

(* The monotonicity check computes the signs of the partial derivatives
   on one box. The token argument is unused for this entry point. *)
let nc_gradient_prefix =
  let extend st th = nc_compile_one st (REWRITE_RULE[nl_sc] (SPEC_ALL th)) in
  let extended = rev_itlist (fun eq state -> extend state eq)
          [nl_sgn;nl_gsgn;nl_gtest4b;nl_gtest4] nc_jets in
  let prefix = lazy (time nc_prefix extended) in
  fun () -> Lazy.force prefix;;

let nc_gradient call =
  let tok = `tokens:cval` in
  let m,p,th = nc_instantiate (nc_gradient_prefix ()) tok call in
  let step = SPECL [nc_time;tok] th in
  let some_time = mk_exists(nc_time,lhand(concl step)) in
  let accepted = nc_vm_run m p [] in
  CHOOSE(tok,accepted) (CHOOSE(nc_time,ASSUME some_time) (UNDISCH step));;

needs "../nl/nc_mono.ml";;
needs "../nl/nc_sharp.ml";;

let nc_sharp source id streams =
  let target = hd source.nl_cases in
  let plan = List.assoc id nl_sharp_plans in
  let case0 = nl_with_bounds target plan.nl_sp_mono in
  let point = nl_sharp_point_thm target plan in
  let mono = nl_mono_case case0 plan.nl_sp_flags plan.nl_sp_corner point in
  let piece bounds tokens =
    let goal = nl_with_bounds target bounds in
    let record,pads = nl_pad_record (nl_record_term goal) in
    let cell = nl_make_cell 10 record in
    let progs = nl_make_progs3 (map (nl_get_pkg3 10) record.nl_functions) in
    nl_final_thm_pad record cell (nc_pass progs cell tokens) pads in
  match map2 piece plan.nl_sp_others streams with
  | [] -> mono
  | rest -> nl_sharp_combine target (mono::rest) plan.nl_sp_splits;;
