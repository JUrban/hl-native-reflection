(* In a series only the interval cells and certificate streams change.
   The same expression program is a parameter of the recursive check. *)
needs "../../proof/nl_batchproof.ml";;
needs "../../proof/nl_fields.ml";;

let nc_series = define
 `(nc_series (Cexp_num z) prog tok = Cexp_num 1) /\
  (nc_series (Cexp_pair job jobs) prog tok =
    Cexp_if (Cexp_eq (nl_cert4 (nc_take_tokens tok (Cexp_fst job))
                              (Cexp_snd job) prog) (Cexp_num 1))
            (nc_series jobs prog (nc_drop_tokens tok (Cexp_fst job)))
            (Cexp_num 0))`;;

let NC_SERIES_CODE = prove
 (`!all prog tok. nc_series all prog tok =
    Cexp_if (Cexp_ispair all)
      (let job = Cexp_fst all in
       Cexp_if (Cexp_eq (nl_cert4 (nc_take_tokens tok (Cexp_fst job))
                                  (Cexp_snd job) prog) (Cexp_num 1))
               (nc_series (Cexp_snd all) prog (nc_drop_tokens tok (Cexp_fst job)))
               (Cexp_num 0))
      (Cexp_num 1)`,
  MATCH_MP_TAC cval_INDUCT THEN
  REWRITE_TAC[nc_series;cexp_ispair_def;cexp_if_def;cexp_fst_def;cexp_snd_def;
              LET_DEF;LET_END_DEF]);;

let nc_series_fn = new_definition
 `nc_series_fn tok prog jobs = nc_series jobs prog tok`;;

let NC_SERIES_SPLIT = prove
 (`!n a b rest.
     (?tok. nc_series_fn tok b (Cexp_pair (Cexp_pair n a) rest) = Cexp_num 1)
     ==> (?tok. nl_cert4 tok a b = Cexp_num 1) /\
         (?tok. nc_series_fn tok b rest = Cexp_num 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nc_series_fn;nc_series;cexp_fst_def;cexp_snd_def] THEN
  DISCH_THEN(X_CHOOSE_THEN `tok:cval` MP_TAC) THEN
  REWRITE_TAC[cexp_eq_def] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[cexp_if_def;injectivity "cval";ARITH] THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [EXISTS_TAC `nc_take_tokens tok n`;EXISTS_TAC `nc_drop_tokens tok n`] THEN
  ASM_REWRITE_TAC[]);;

let nc_series_template =
  let eqs = map SPEC_ALL [NC_TAKE_CODE;NC_DROP_CODE;NC_SERIES_CODE;nc_series_fn] in
  let code = rev_itlist (fun eq state -> nc_compile_direct state eq)
                eqs (nc_fields_jets ()) in
  let p = time nc_template (time nc_prefix code) in fun () -> p;;

(* The interpreter receives the common expression program once. Its
   literal proof has a fixed trailer and can survive group boundaries. *)
let nc_series_link =
  let previous = ref None in
  let load tm tail = match !previous with
    | Some (a,b,result) when tm = a && tail = b -> result
    | _ ->
       let result = nc_literals tm tail in
       previous := Some(tm,tail,result); result in
  fun (records:(term * thm * int list) list) ->
    let call,_,_ = hd records in
    let prog = rand call in
    let cell a b = if b <> prog then failwith "nc_series_link: mixed" else a in
    let link jobs =
      let call = list_mk_comb (`nc_series_fn`,[`tokens:cval`;prog;jobs]) in
      nc_literal_with load (nc_series_template ()) call in
    nc_split_link NC_SERIES_SPLIT cell link records;;
