(* The reciprocal routine can see a denominator wider than one limb.
   Double the denominator until it exceeds the numerator, then reconstruct
   the quotient bits and remainders on the return path. *)
needs "../../proof/vm_prefix.ml";;

let NC_DIV_PAIR = prove
 (`!m n. ~(n = 0)
     ==> let q = m DIV (n+n) in let r = m MOD (n+n) in
         if r < n then m DIV n = q+q /\ m MOD n = r
         else m DIV n = (q+q)+1 /\ m MOD n = r-n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  MP_TAC (SPECL [`m:num`;`n+n:num`] DIVISION) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB] THEN
  STRIP_TAC THEN COND_CASES_TAC THEN MATCH_MP_TAC DIVMOD_UNIQ THEN
  REWRITE_TAC[RIGHT_ADD_DISTRIB;MULT_CLAUSES] THEN ASM_ARITH_TAC);;

let nc_divrem = new_definition
 `nc_divrem a b = Cexp_pair (Cexp_div a b) (Cexp_mod a b)`;;

let NC_DIVREM_FST = prove
 (`!a b. Cexp_div a b = Cexp_fst (nc_divrem a b)`,
  REWRITE_TAC[nc_divrem;cexp_fst_def]);;

let NC_DIVREM_STEP = prove
 (`!a b. nc_divrem a b =
    Cexp_if (Cexp_ispair a) (Cexp_pair (Cexp_num 0) (Cexp_num 0))
     (Cexp_if (Cexp_ispair b) (Cexp_pair (Cexp_num 0) a)
       (Cexp_if (Cexp_less b (Cexp_num 18446744073709551616))
         (Cexp_pair (Cexp_div a b) (Cexp_mod a b))
         (Cexp_if (Cexp_less a b) (Cexp_pair (Cexp_num 0) a)
           (let t = nc_divrem a (Cexp_add b b) in
            let q = Cexp_fst t in let r = Cexp_snd t in
            let s = Cexp_add q q in
            Cexp_if (Cexp_less r b) (Cexp_pair s r)
              (Cexp_pair (Cexp_add s (Cexp_num 1)) (Cexp_sub r b))))))`,
  MATCH_MP_TAC cval_INDUCT THEN CONJ_TAC THENL
   [X_GEN_TAC `m:num` THEN MATCH_MP_TAC cval_INDUCT THEN CONJ_TAC THENL
     [X_GEN_TAC `n:num`;REPEAT STRIP_TAC];REPEAT STRIP_TAC THEN
    SPEC_TAC (`b:cval`,`b:cval`) THEN MATCH_MP_TAC cval_INDUCT THEN
    REPEAT STRIP_TAC] THEN
  REWRITE_TAC[nc_divrem;cexp_ispair_def;cexp_if_def;cexp_div_def;cexp_mod_def;
    LET_DEF;LET_END_DEF;cexp_fst_def;cexp_snd_def;cexp_add_def;cexp_sub_def;
    cexp_less_def] THEN
  ASM_CASES_TAC `n:num < 18446744073709551616` THEN ASM_REWRITE_TAC[cexp_if_def] THEN
  ASM_CASES_TAC `m:num < n` THEN ASM_SIMP_TAC[cexp_if_def;DIV_LT;MOD_LT] THEN
  MP_TAC (SPECL [`m:num`;`n:num`] NC_DIV_PAIR) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  COND_CASES_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[cexp_if_def]);;
