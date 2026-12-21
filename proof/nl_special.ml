(* The side conditions in the arc proof and the ordinary pieces of the
   sharp cases use exactly the same V4 checker as the main family. *)
needs "../../proof/nl_native.ml";;
needs "../../proof/nl_wide.ml";;

let nc_pass progs cell tokens =
  let tok = `tokens:cval` in
  let stack = nl_cv_pair cell.nl_cell_term `Cexp_num 0` in
  let call = list_mk_comb (`nl_cert4`,[tok;stack;rand(concl progs.nl_ps_enc)]) in
  let size,x,exec = nc_literal_instance (nc_wide_template ()) call in
  let accepted = MP exec (nc_vm_run size x tokens) in
  let head = AP_TERM (list_mk_comb (`nl_cert4`,[tok;stack])) progs.nl_ps_enc in
  let ok = EQ_MP (SYM(AP_TERM `nl_true`
             (TRANS head (ASSUME (mk_eq(call,`Cexp_num 1`)))))) NL_TRUE_ONE in
  let pass = MP (SPECL [progs.nl_ps_term;tok;cell.nl_cell_term] NL_CERT_SOUND_V4)
                (CONJ progs.nl_ps_wfs ok) in
  let pass' = CHOOSE(tok,accepted) pass in
  CONV_RULE (RATOR_CONV (RAND_CONV (K progs.nl_ps_funs))) pass';;

needs "../nl/nc_arc.ml";;

let nc_arc_prepare id source =
  nl_arc_dump (nl_prepare_source source) id 0;
  ignore(List.assoc id !nl_arc_tbl);;

let nc_arc id streams =
  let prep = List.assoc id !nl_arc_tbl in
  let pass = nl_arc_pass prep (hd streams) (tl streams) in
  nl_final_thm_pad prep.nl_arc_record prep.nl_arc_cell pass prep.nl_arc_pads;;
