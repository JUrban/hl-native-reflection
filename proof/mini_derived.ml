(* A stock conversion, producing exactly the equality used by NC_MINI_FINISH.
   Keep the running maximum as a numeral to avoid a deep redex or duplication. *)
needs "../../proof/mini.ml";;

let NC_MAX_STEP = prove
 (`!k i m. nc_max k i = m ==> nc_max k (i+1) = MAX m (nc_box k i)`,
  SIMP_TAC[GSYM ADD1; nc_max]);;

let nc_eval_max k =
  let base = SPEC (mk_small_numeral k) (GEN_ALL (CONJUNCT1 nc_max)) in
  let eval_box = REWR_CONV nc_box THENC NUM_REDUCE_CONV in
  let step th =
    CONV_RULE
     (LAND_CONV (RAND_CONV NUM_ADD_CONV) THENC
      RAND_CONV (RAND_CONV eval_box THENC REWR_CONV MAX THENC NUM_REDUCE_CONV))
     (MATCH_MP NC_MAX_STEP th) in
  funpow k step base;;

let nc_finish_max th =
  let finish = SPEC (rhs (concl th)) NC_MINI_FINISH in
  let bound = rand (lhand (concl finish)) in
  MP finish (CONJ th (EQT_ELIM (NUM_REDUCE_CONV bound)));;
