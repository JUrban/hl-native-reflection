(* An instruction reads the old stack at offsets i and j, pops d slots
   and usually pushes one value. A continuation describes the rest of
   the run. Successful termination requires exactly the number one.
   Programs compiled from HOL must justify the selected stack offsets.
   The machine may always reject, including on invalid memory accesses. *)
needs "../../proof/contract.ml";;
needs "../nl/nc_cval.ml";;

let nc_pop = new_recursive_definition num_RECURSION
 `(nc_pop 0 (vs:cval list) = vs) /\
  (nc_pop (SUC n) vs = nc_pop n (TL vs))`;;

let nc_address = define
 `(nc_address (Cexp_num n) = n) /\
  (nc_address (Cexp_pair x y) = 0)`;;

let nc_alu = new_definition
 `nc_alu op imm x y =
    if op = 4 then Cexp_num imm else
    if op = 5 then x else
    if op = 6 then Cexp_pair x y else
    if op = 7 then Cexp_fst x else
    if op = 8 then Cexp_snd x else
    if op = 9 then Cexp_ispair x else
    if op = 10 then Cexp_eq x y else
    if op = 11 then Cexp_less x y else
    if op = 12 then Cexp_add x y else
    if op = 13 then Cexp_sub x y else
    if op = 14 then Cexp_mul x y else
    if op = 15 then Cexp_div x y else
    if op = 16 then Cexp_mod x y else x`;;

let nc_step = new_definition
 `nc_step (op,i,j,d,imm) (k:num->cval list->bool) pc vs <=>
    let x = EL i vs and y = EL j vs and tail = nc_pop d vs in
    if op = 0 then x = Cexp_num 1 else
    if op = 1 then k imm tail else
    if op = 2 then
      k (if Cexp_if x (Cexp_num 1) (Cexp_num 0) = Cexp_num 1
         then SUC pc else imm) tail else
    if op = 3 then k (nc_address y) (CONS x tail) else
    k (SUC pc) (CONS (nc_alu op imm x y) tail)`;;

let nc_run = new_recursive_definition num_RECURSION
 `(!pr pc vs. nc_run pr 0 pc vs <=> F) /\
  (!pr n pc vs. nc_run pr (SUC n) pc vs <=>
                nc_step (pr pc) (nc_run pr n) pc vs)`;;

let NC_STEP_MONO = prove
 (`!ins k k' pc vs.
      (!a s. k a s ==> k' a s)
      ==> nc_step ins k pc vs ==> nc_step ins k' pc vs`,
  REWRITE_TAC[FORALL_PAIR_THM; nc_step; LET_DEF; LET_END_DEF] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM_MESON_TAC[]);;

let NC_RUN_MORE = prove
 (`!pr n pc vs. nc_run pr n pc vs ==> nc_run pr (SUC n) pc vs`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[nc_run]; REPEAT GEN_TAC THEN
    ONCE_REWRITE_TAC[nc_run] THEN MATCH_MP_TAC NC_STEP_MONO THEN
    ASM_REWRITE_TAC[]]);;

(* A block summary transports all successful runs, without assuming
   termination of any recursive HOL function on arbitrary stack data. *)
let nc_block = new_definition
 `nc_block pr bound entry args exit result <=>
    !n. n <= bound ==> nc_run pr n entry args ==> nc_run pr n exit result`;;

let NC_BLOCK_REFL = prove
 (`!pr bound pc vs. nc_block pr bound pc vs pc vs`,
  REWRITE_TAC[nc_block]);;

let NC_BLOCK_TRANS = prove
 (`!pr bound pc vs pc' vs' pc'' vs''.
     nc_block pr bound pc vs pc' vs' /\ nc_block pr bound pc' vs' pc'' vs''
     ==> nc_block pr bound pc vs pc'' vs''`,
  REWRITE_TAC[nc_block] THEN MESON_TAC[]);;

let NC_BLOCK_START = prove
 (`!pr bound pc vs pc' vs'.
    (!n. n < bound
         ==> nc_step (pr pc) (nc_run pr n) pc vs ==> nc_run pr n pc' vs')
    ==> nc_block pr bound pc vs pc' vs'`,
  REWRITE_TAC[nc_block] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  INDUCT_TAC THENL [REWRITE_TAC[nc_run]; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `SUC n <= m <=> n < m`] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [nc_run] THEN
  DISCH_TAC THEN MATCH_MP_TAC NC_RUN_MORE THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[]);;
