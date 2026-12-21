needs "../../proof/tame_walk.ml";;
needs "../../proof/tame_tabcheck.ml";;

let nc_walk_fn = new_definition
 `nc_walk_fn (tok:cval) start data =
    Cexp_less (Cexp_num 0)
     (c_walk7 (Cexp_fst start) (Cexp_snd start) (Cexp_fst data)
              (Cexp_fst (Cexp_snd data)) (Cexp_snd (Cexp_snd data)))`;;

let NC_WALK_ACCEPT = prove
 (`!n. (Cexp_less (Cexp_num 0) (Cexp_num n) = Cexp_num 1) <=> ~(n = 0)`,
  REWRITE_TAC[cexp_less_def;injectivity "cval"] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_ARITH_TAC);;

let nc_walk_template =
  let p = time nc_tame_compile nc_walk_fn in fun () -> p;;
