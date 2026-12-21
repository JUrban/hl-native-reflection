needs "../../proof/vm_path.ml";;

let NC_PATH_NOW = prove
 (`!stk goal s. goal s ==> nc_vm_path stk goal s`,
  REWRITE_TAC[nc_vm_path] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC (GEN_ALL(CONJUNCT1(SPEC_ALL eventually_RULES))) THEN ASM_REWRITE_TAC[NC_FRAME_REFL]);;

let NC_PATH_CHAIN = prove
 (`!stk goal s t.
    nc_frame stk s t /\ nc_vm_path stk goal t
    ==> eventually x86 (\u. goal u /\ nc_frame stk s u) t`,
  REWRITE_TAC[nc_vm_path] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o check (fun th -> can (find_term (fun t -> t = `x86`)) (concl th))) THEN
  MATCH_MP_TAC (REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
  ASM_MESON_TAC[NC_FRAME_JOIN]);;

let NC_ADVANCE = prove
 (`!P Q C. ensures x86 P Q C ==>
      !pc stk m x program s goal. nc_env pc stk m x program s ==>
         C subsumed nc_frame stk /\ P s /\
         (!t. nc_env pc stk m x program t ==> C s t ==> Q t ==> nc_vm_path stk goal t)
         ==> nc_vm_path stk goal s`,
  REWRITE_TAC[ensures;subsumed] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `s:x86state` o check
    (fun th -> can (find_term (fun t -> t = `x86`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC RAND_CONV [nc_vm_path] THEN
  MATCH_MP_TAC (MESON[EVENTUALLY_IMP_EVENTUALLY]
     `(!t. P t ==> eventually x86 Q t) ==> eventually x86 P s ==> eventually x86 Q s`) THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NC_PATH_CHAIN THEN ASM_MESON_TAC[NC_ENV_KEEP]);;
