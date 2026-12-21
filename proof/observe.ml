(* The processor stops on INT3. In the model the preceding state has no
   step. At that boundary even eventual correctness forces the postcondition. *)
needs "../../proof/contract.ml";;

let NC_DECODE_TRAP = prove
 (`!l. decode (CONS (word 204) l) = NONE`,
  GEN_TAC THEN REWRITE_TAC[decode; read_prefixes] THEN
  CONV_TAC (ONCE_DEPTH_CONV BITMATCH_SEQ_CONV) THEN
  REWRITE_TAC[obind; read_REX_prefix] THEN
  CONV_TAC (ONCE_DEPTH_CONV BITMATCH_SEQ_CONV) THEN
  CONV_TAC (ONCE_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[decode_aux; read_byte_val; obind] THEN
  CONV_TAC (ONCE_DEPTH_CONV BITMATCH_SEQ_CONV) THEN REFL_TAC);;

let NC_TRAP_STUCK = prove
 (`!s. bytes_loaded s (read RIP s) [word 204] ==> ~(?t. x86 s t)`,
  REWRITE_TAC[x86; x86_decode] THEN
  SUBGOAL_THEN
   `!l s pc. bytes_loaded s pc [word 204] /\ bytes_loaded s pc l
             ==> decode l = NONE`
  (fun th -> MESON_TAC[th; option_DISTINCT]) THEN
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[decode; read_prefixes; obind]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)
    [GSYM (prove (`!h:byte t. APPEND [h] t = CONS h t`, REWRITE_TAC[APPEND]))] THEN
  REWRITE_TAC[bytes_loaded_append] THEN
  STRIP_TAC THEN SUBGOAL_THEN `h:byte = word 204` SUBST1_TAC THENL
   [ASM_MESON_TAC[bytes_loaded_unique; LENGTH; CONS_11];
    REWRITE_TAC[NC_DECODE_TRAP]]);;

(* Finite observed prefix. A further step is allowed only before return. *)
let nc_path_RULES,nc_path_INDUCT,nc_path_CASES =
 new_inductive_definition
  `(!s:A. nc_path step stop s s) /\
   (!s t u:A. ~stop s /\ step s t /\ nc_path step stop t u
              ==> nc_path step stop s u)`;;

let NC_FIRST_STOP = prove
 (`!step stop (s:A) u. nc_path step stop s u ==>
    !P. eventually step P s /\ (!v. P v ==> stop v) /\
        ~(?t. step u t) ==> P u`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC nc_path_INDUCT THEN
  CONJ_TAC THEN REPEAT GEN_TAC THENL
   [MESON_TAC[eventually_CASES]; ALL_TAC] THEN
  STRIP_TAC THEN GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [eventually_CASES] THEN
  ASM_MESON_TAC[]);;

let NC_OBSERVE = prove
 (`!pre post frame s u returnaddress.
     ensures x86 pre post frame /\ pre s /\
     (!v. post v ==> read RIP v = returnaddress) /\
     nc_path x86 (\v. read RIP v = returnaddress) s u /\
     bytes_loaded u (read RIP u) [word 204]
     ==> post u /\ frame s u`,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`x86`; `\v. read RIP v = returnaddress`; `s:x86state`; `u:x86state`]
    NC_FIRST_STOP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `\v:x86state. post v /\ frame (s:x86state) v`) THEN
  ASM_SIMP_TAC[NC_TRAP_STUCK] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;
