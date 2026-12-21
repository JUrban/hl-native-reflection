(* The source theorem for each record needs some accepted stream. We
   supply one combined stream. Lengths and tokens are both untrusted. *)
needs "../../proof/nl_direct.ml";;

let nc_take_tokens = define
 `(nc_take_tokens (Cexp_num z) n = Cexp_num 0) /\
  (nc_take_tokens (Cexp_pair h t) n =
    Cexp_if (Cexp_eq n (Cexp_num 0)) (Cexp_num 0)
      (Cexp_pair h (nc_take_tokens t (Cexp_sub n (Cexp_num 1)))))`;;

let nc_drop_tokens = define
 `(nc_drop_tokens (Cexp_num z) n = Cexp_num 0) /\
  (nc_drop_tokens (Cexp_pair h t) n =
    Cexp_if (Cexp_eq n (Cexp_num 0)) (Cexp_pair h t)
      (nc_drop_tokens t (Cexp_sub n (Cexp_num 1))))`;;

let NC_TAKE_CODE = prove
 (`!tokens n. nc_take_tokens tokens n =
    Cexp_if (Cexp_ispair tokens)
      (Cexp_if (Cexp_eq n (Cexp_num 0)) (Cexp_num 0)
        (Cexp_pair (Cexp_fst tokens)
          (nc_take_tokens (Cexp_snd tokens) (Cexp_sub n (Cexp_num 1)))))
      (Cexp_num 0)`,
  MATCH_MP_TAC cval_INDUCT THEN
  REWRITE_TAC[nc_take_tokens;cexp_ispair_def;cexp_if_def;cexp_fst_def;cexp_snd_def]);;

let NC_DROP_CODE = prove
 (`!tokens n. nc_drop_tokens tokens n =
    Cexp_if (Cexp_ispair tokens)
      (Cexp_if (Cexp_eq n (Cexp_num 0)) tokens
        (nc_drop_tokens (Cexp_snd tokens) (Cexp_sub n (Cexp_num 1))))
      (Cexp_num 0)`,
  MATCH_MP_TAC cval_INDUCT THEN
  REWRITE_TAC[nc_drop_tokens;cexp_ispair_def;cexp_if_def;cexp_fst_def;cexp_snd_def]);;

let nc_check_many = define
 `(nc_check_many (Cexp_num z) tok = Cexp_num 1) /\
  (nc_check_many (Cexp_pair job jobs) tok =
    Cexp_if (Cexp_eq (nl_cert4 (nc_take_tokens tok (Cexp_fst job))
                          (Cexp_fst (Cexp_snd job)) (Cexp_snd (Cexp_snd job)))
                     (Cexp_num 1))
            (nc_check_many jobs (nc_drop_tokens tok (Cexp_fst job)))
            (Cexp_num 0))`;;

let NC_MANY_CODE = prove
 (`!all tok. nc_check_many all tok =
    Cexp_if (Cexp_ispair all)
      (let job = Cexp_fst all in
       Cexp_if (Cexp_eq (nl_cert4 (nc_take_tokens tok (Cexp_fst job))
                          (Cexp_fst (Cexp_snd job)) (Cexp_snd (Cexp_snd job)))
                      (Cexp_num 1))
          (nc_check_many (Cexp_snd all) (nc_drop_tokens tok (Cexp_fst job)))
          (Cexp_num 0))
      (Cexp_num 1)`,
  MATCH_MP_TAC cval_INDUCT THEN
  REWRITE_TAC[nc_check_many;cexp_ispair_def;cexp_if_def;cexp_fst_def;cexp_snd_def;
              LET_DEF;LET_END_DEF]);;

let nc_many_fn = new_definition
 `nc_many_fn tok jobs (pad:cval) = nc_check_many jobs tok`;;

let NC_MANY_SPLIT = prove
 (`!n a b rest.
     (?tok. nc_many_fn tok
         (Cexp_pair (Cexp_pair n (Cexp_pair a b)) rest) (Cexp_num 0) = Cexp_num 1)
     ==> (?tok. nl_cert4 tok a b = Cexp_num 1) /\
         (?tok. nc_many_fn tok rest (Cexp_num 0) = Cexp_num 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nc_many_fn;nc_check_many;cexp_fst_def;cexp_snd_def] THEN
  DISCH_THEN(X_CHOOSE_THEN `tok:cval` MP_TAC) THEN
  REWRITE_TAC[cexp_eq_def] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[cexp_if_def;injectivity "cval";ARITH] THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [EXISTS_TAC `nc_take_tokens tok n`;EXISTS_TAC `nc_drop_tokens tok n`] THEN
  ASM_REWRITE_TAC[]);;
