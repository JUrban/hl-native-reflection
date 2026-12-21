needs "../../proof/nl_statement.ml";;
needs "../../proof/nl_prefix.ml";;

(* The program is the first argument of nc_fetch in the premise. Keep
   this theorem out of the toplevel printer because its numeral is large. *)
let nc_v4_link source index =
  let call,statement = nc_v4_statement source index in
  let tok = `tokens:cval` in
  let n,x,compiled = nc_instantiate (nc_jet_prefix ()) tok call in
  let step = SPECL [nc_time;tok] compiled in
  let run = lhand(concl step) in
  let some_time = mk_exists(nc_time,run) in
  let some_run = mk_exists(tok,some_time) in
  let success = EXISTS(lhand(concl statement),tok) (UNDISCH step) in
  let pass = CHOOSE(tok,ASSUME some_run)
                    (CHOOSE(nc_time,ASSUME some_time) success) in
  let result = DISCH some_run (MP statement pass) in
  if hyp result <> [] then failwith "nc_v4_link: unresolved premise";
  n,x,result;;
