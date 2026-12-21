needs "../../proof/mini_machine.ml";;
needs "../../proof/mini_derived.ml";;
needs "../../proof/conversions.ml";;

let nc_mini_program = REWRITE_RULE[nc_mini_mc] NC_MINI;;

let nc_native_max k =
  let result = nc_apply nc_mini_program (mk_small_numeral k) `0` in
  CONJUNCT2 (CONJUNCT2 result);;

let nc_mini_check () =
  let before = length (x86_runs()) in
  let refuse k =
    let msg = try ignore (nc_native_max k); "accepted"
              with Failure msg -> msg in
    if msg <> "X86_RUN: missing result" then failwith ("bad guard: " ^ msg) in
  refuse 0; refuse 1073741825;
  List.iter (fun k ->
    if not (equals_thm (nc_eval_max k) (nc_native_max k)) then
      failwith "midpoint-radius disagreement") [1;2;3;31;256];
  let th = nc_finish_max (nc_native_max 8192) in
  if length (x86_runs()) <> before + 6 || hyp th <> [] then failwith "audit";
  th;;
