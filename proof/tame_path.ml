(* The witness holds the claimed intermediate stacks, last first.
   Check each edge against the original part7 and return a number
   between steps to release the child generator's temporary data. *)
needs "../../proof/tame_forest.ml";;

let nc_reach = define
 `(nc_reach (Cexp_num n) root szs stages =
     Cexp_eq root (Cexp_fst stages)) /\
  (nc_reach (Cexp_pair h t) root szs stages =
     Cexp_if (nc_reach t root szs (Cexp_snd stages))
       (Cexp_eq (c_part7 (Cexp_pair h (Cexp_num 0))
                  (Cexp_fst (Cexp_snd stages)) szs)
                (Cexp_fst stages))
       (Cexp_num 0))`;;

let NC_REACH_CODE = prove
 (`!path root szs stages. nc_reach path root szs stages =
    Cexp_if (Cexp_ispair path)
      (Cexp_if (nc_reach (Cexp_snd path) root szs (Cexp_snd stages))
         (Cexp_eq (c_part7 (Cexp_pair (Cexp_fst path) (Cexp_num 0))
                    (Cexp_fst (Cexp_snd stages)) szs)
                  (Cexp_fst stages))
         (Cexp_num 0))
      (Cexp_eq root (Cexp_fst stages))`,
  MATCH_MP_TAC cval_INDUCT THEN
  REWRITE_TAC[nc_reach;cexp_ispair_def;cexp_if_def;cexp_fst_def;cexp_snd_def]);;

let NC_PATH_IF = prove
 (`!b x. ~(Cexp_if b x (Cexp_num 0) = Cexp_num 0)
          ==> ~(b = Cexp_num 0) /\ ~(x = Cexp_num 0)`,
  MATCH_MP_TAC cval_INDUCT THEN REWRITE_TAC[cexp_if_def] THEN
  INDUCT_TAC THEN REWRITE_TAC[cexp_if_def;injectivity "cval";NOT_SUC]);;

let NC_PATH_EQ = prove
 (`!x y. ~(Cexp_eq x y = Cexp_num 0) ==> x = y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cexp_eq_def] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let NC_REACH_CORRECT = prove
 (`!path root szs stages.
     ~(nc_reach path root szs stages = Cexp_num 0)
     ==> c_part7 path root szs = Cexp_fst stages`,
  MATCH_MP_TAC cval_INDUCT THEN CONJ_TAC THENL
   [REWRITE_TAC[nc_reach;c_part7;NC_PATH_EQ];
    REPEAT GEN_TAC THEN DISCH_THEN (LABEL_TAC "ih" o CONJUNCT2) THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[nc_reach] THEN
    DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "step") (MP_TAC o MATCH_MP NC_PATH_EQ)
                  o MATCH_MP NC_PATH_IF) THEN
    USE_THEN "step" (fun th -> USE_THEN "ih" (fun ih ->
      REWRITE_TAC[c_part7;MATCH_MP ih th]))]);;
