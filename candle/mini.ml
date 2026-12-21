(* The same two numerical definitions as proof/mini.ml. *)
let nc_box = new_definition
 `nc_box k i = (2*i+1)*(2*k-(2*i+1)) + 2*k + 1`;;

let nc_max = new_recursive_definition num_RECURSION
 `(nc_max k 0 = 0) /\
  (nc_max k (SUC i) = MAX (nc_max k i) (nc_box k i))`;;

let nc_cbox = new_definition
 `nc_cbox k i =
    let m = Cexp_add (Cexp_mul (Cexp_num 2) i) (Cexp_num 1) in
    let s = Cexp_mul (Cexp_num 2) k in
    Cexp_add (Cexp_add (Cexp_mul m (Cexp_sub s m)) s) (Cexp_num 1)`;;

let nc_larger = new_definition
 `nc_larger a b = Cexp_if (Cexp_less a b) b a`;;

let nc_fold = new_recursive_definition num_RECURSION
 `(nc_fold k 0 = Cexp_num 0) /\
  (nc_fold k (SUC i) = nc_larger (nc_fold k i) (nc_cbox k (Cexp_num i)))`;;

let nc_eval = define
 `(nc_eval k (Cexp_num n) = nc_fold k n) /\
  (nc_eval k (Cexp_pair a b) = Cexp_num 0)`;;

let NC_EVAL_COMPUTE = prove
 (`!k n. nc_eval k n =
    Cexp_if (Cexp_less (Cexp_num 0) n)
      (let i = Cexp_sub n (Cexp_num 1) in
       nc_larger (nc_eval k i) (nc_cbox k i))
      (Cexp_num 0)`,
  GEN_TAC THEN MATCH_MP_TAC cval_INDUCT THEN
  CONJ_TAC THENL [INDUCT_TAC; REPEAT GEN_TAC] THEN
  REWRITE_TAC[cexp_less_def; LT_REFL; LT_0; cexp_if_def;
              cexp_sub_def; SUC_SUB1; LET_DEF; LET_END_DEF; nc_eval; nc_fold]);;

let NC_CANDLE_EQ = prove
 (`!k n. nc_eval (Cexp_num k) (Cexp_num n) = Cexp_num (nc_max k n)`,
  REWRITE_TAC[nc_eval] THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ADD_ASSOC; nc_fold; nc_max; nc_larger; nc_cbox; nc_box; LET_DEF; LET_END_DEF;
                  cexp_add_def; cexp_sub_def; cexp_mul_def; cexp_less_def;
                  ARITH_RULE `MAX a b = if a < b then b else a`] THEN
  COND_CASES_TAC THEN REWRITE_TAC[cexp_if_def]);;

let nc_eqs = map SPEC_ALL [nc_cbox;nc_larger;NC_EVAL_COMPUTE];;
let nc_candle_check k =
  let n = mk_small_numeral k in
  let c = mk_comb (`Cexp_num`,n) in
  let tm = list_mk_comb (`nc_eval`,[c;c]) in
  let result = compute nc_eqs tm in
  let eq = TRANS (SYM (SPECL [n;n] NC_CANDLE_EQ)) result in
  REWRITE_RULE[injectivity "cval"] eq;;

let nc_candle_grid k expected =
  let run i =
    print_endline ("NC_BEGIN " ^ string_of_int i);
    let th = nc_candle_check k in
    print_endline ("NC_END " ^ string_of_int i);
    if not (hyp th = [] && aconv (concl th) expected)
    then failwith "incorrect Candle result"
    else print_endline "NC_CANDLE_MATCH" in
  do_list run [1;2;3;4;5];;

let nc_candle_run () = nc_candle_grid 8192 `nc_max 8192 8192 = 67125248`;;
print_endline "NC_CANDLE_LOADED";;
