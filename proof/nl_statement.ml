needs "../../proof/nl_records.ml";;
needs "../nl/nc_closed.ml";;

(* The witness is private to the interpreter. Any successful cval stream
   suffices, even if an untrusted front end supplied the wrong subdivision. *)
let nc_cell_claim finish record cell pads =
  let progs = nl_make_progs3 (map (nl_get_pkg3 10) record.nl_functions) in
  let tok = `tokens:cval` in
  let stack = nl_cv_pair cell.nl_cell_term `Cexp_num 0` in
  let call = list_mk_comb (`nl_cert4`,[tok;stack;rand(concl progs.nl_ps_enc)]) in
  let accepted = mk_eq (call,`Cexp_num 1`) in
  let premise = mk_exists (tok,accepted) in
  let head = AP_TERM (list_mk_comb (`nl_cert4`,[tok;stack])) progs.nl_ps_enc in
  let ok = EQ_MP (SYM(AP_TERM `nl_true` (TRANS head (ASSUME accepted)))) NL_TRUE_ONE in
  let pass = MP (SPECL [progs.nl_ps_term;tok;cell.nl_cell_term] NL_CERT_SOUND_V4)
                (CONJ progs.nl_ps_wfs ok) in
  let pass' = CONV_RULE (RATOR_CONV (RAND_CONV (K progs.nl_ps_funs))) pass in
  let final = finish record cell (CHOOSE(tok,ASSUME premise) pass') pads in
  call,DISCH premise final;;

let nc_statement_using finish src index =
  let bare = try nl_record src index with
    Failure msg when msg = "find" -> nl_record0 src index in
  let record,pads = nl_pad_record bare in
  let cell = nl_make_cell 10 record in
  let call,th = nc_cell_claim finish record cell pads in
  if hyp th <> [] || not (aconv (rand(concl th)) record.nl_target)
  then failwith "nc_statement_using: target or hypotheses";
  call,th;;

let nc_v4_statement = nc_statement_using nl_final_thm_pad;;
