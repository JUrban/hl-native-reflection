(* The untrusted scheduler may propose intermediate stacks. A number
   in place of the list requests the original direct path computation. *)
needs "../../proof/tame_path.ml";;
needs "../../proof/vm_direct.ml";;

let nc_path_check = new_definition
 `nc_path_check ws p r s b f h a =
    Cexp_if (Cexp_ispair ws)
      (Cexp_if (nc_reach p r s ws)
        (c_checkforest7 (Cexp_num 0) (Cexp_fst ws) s b f h a)
        (Cexp_num 0))
      (c_checkforest7 p r s b f h a)`;;

let nc_path_fn = new_definition
 `nc_path_fn (tok:cval) start data =
    let st = Cexp_snd start in
    nc_path_check (Cexp_fst start)
                  (Cexp_fst st) (Cexp_fst (Cexp_snd st))
                  (Cexp_fst (Cexp_snd (Cexp_snd st)))
                  (Cexp_snd (Cexp_snd (Cexp_snd st)))
                  (Cexp_fst data) (Cexp_fst (Cexp_snd data))
                  (Cexp_snd (Cexp_snd data))`;;

let NC_PATH_TRUE = prove
 (`!b x. Cexp_if b x (Cexp_num 0) = Cexp_num 1
          ==> ~(b = Cexp_num 0) /\ x = Cexp_num 1`,
  MATCH_MP_TAC cval_INDUCT THEN REWRITE_TAC[cexp_if_def;injectivity "cval";ARITH] THEN
  INDUCT_TAC THEN REWRITE_TAC[cexp_if_def;injectivity "cval";NOT_SUC;ARITH]);;

let NC_PATH_SUCCESS = prove
 (`!ws a b c d e f g.
    (?tok. nc_path_fn tok (Cexp_pair ws (Cexp_pair a (Cexp_pair b (Cexp_pair c d))))
                         (Cexp_pair e (Cexp_pair f g)) = Cexp_num 1)
    ==> c_checkforest7 a b c d e f g = Cexp_num 1`,
  MATCH_MP_TAC cval_INDUCT THEN
  REWRITE_TAC[nc_path_fn;nc_path_check;cexp_fst_def;cexp_snd_def;EXISTS_SIMP;
              LET_DEF;LET_END_DEF;cexp_ispair_def;cexp_if_def] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN REPEAT GEN_TAC THEN
  DISCH_THEN (fun th ->
    let ok,eq = CONJ_PAIR(MATCH_MP NC_PATH_TRUE th) in
    MP_TAC eq THEN REWRITE_TAC[c_checkforest7;c_part7;cexp_fst_def;MATCH_MP NC_REACH_CORRECT ok]));;

let nc_path_success =
  let vars = fst(strip_forall(concl NC_PATH_SUCCESS))
  and rule = SPEC_ALL NC_PATH_SUCCESS in
  fun args -> INST (zip args vars) rule;;

let nc_path_template =
  let p = time (nc_tame_with nc_compile_direct [nc_path_check;NC_REACH_CODE]) nc_path_fn in
  fun () -> p;;
