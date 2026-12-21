needs "../../proof/vm_chain.ml";;

(* Each block has a different frame. Derive equalities only for components
   absent from that block's frame. All facts come from the ensures theorem. *)
let nc_frame_facts =
  let cache = ref [] in
  fun frame ->
    try assoc frame !cache with Failure _ ->
    let touched r = can (find_term ((=) r)) frame in
    let s = genvar `:x86state` and t = genvar `:x86state` in
    let regs = filter (not o touched)
       [`RBX`;`R12`;`R13`;`RBP`;`RAX`;`RDX`;`R8`;`R9`;`R10`;`RDI`] in
    let facts = map (fun r -> vsubst [s,`s:x86state`;t,`t:x86state`;r,`r:(x86state,int64)component`]
          `read (r:(x86state,int64)component) t = read r s`) regs in
    let facts = if touched `memory` then facts else
      vsubst [s,`s:x86state`;t,`t:x86state`]
          `!base i. nc_words base t i = nc_words base s i` :: facts in
    let tm = list_mk_forall ([s;t],mk_imp(list_mk_comb(frame,[s;t]),list_mk_conj facts)) in
    let th = prove(tm,
      REWRITE_TAC[nc_words;SOME_FLAGS;MAYCHANGE;SEQ_ID] THEN REWRITE_TAC[GSYM SEQ_ASSOC] THEN
      PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN CONV_TAC (TOP_DEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[ASSIGNS_THM;LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REPEAT STRIP_TAC THEN
      CONV_TAC(LAND_CONV(COMPONENTS_READ_OVER_WRITE_ORTHOGONAL_CONV ([],[]))) THEN REFL_TAC) in
    let ext = prove(
      `!u w. (!base i. nc_words base u i = nc_words base w i) <=>
             (!base. nc_words base u = nc_words base w)`,
      REWRITE_TAC[FUN_EQ_THM]) in
    let th = REWRITE_RULE[ext] th in
    cache := (frame,th):: !cache; th;;

let NC_VALUE_OFFSET = prove
 (`!stk. nc_vp stk = word_add (nc_hp stk) (word 50331600)`,
  GEN_TAC THEN REWRITE_TAC[nc_hp;nc_vp] THEN CONV_TAC WORD_RULE);;

let NC_HOP th name ((asl,w) as gl) =
  let s = rand w in
  let env = find (fun t -> let c = concl t in
    fst(strip_comb c) = `nc_env` && rand c = s) (map snd asl) in
  let lemma = MATCH_MP (MATCH_MP NC_ADVANCE th) env in
  let keep = nc_frame_facts (rand(concl th)) in
  (MATCH_MP_TAC lemma THEN BETA_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[nc_frame;SOME_FLAGS;NC_VALUE_OFFSET;WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
      SUBSUMED_MAYCHANGE_TAC; ALL_TAC] THEN
   CONJ_TAC THENL [ASM_REWRITE_TAC[REWRITE_RULE[nc_env] env] THEN NO_TAC; ALL_TAC] THEN
   X_GEN_TAC (mk_var(name,`:x86state`)) THEN DISCH_TAC THEN
   DISCH_THEN(fun f -> ASSUME_TAC f THEN STRIP_ASSUME_TAC (MATCH_MP keep f))) gl;;

let NC_USE th name =
  MP_TAC th THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN TRY ASM_ARITH_TAC;
    DISCH_THEN (fun th -> NC_HOP th name)];;

let nc_final = new_definition
 `nc_final pc ok s <=>
    read RIP s = word(pc+0x3d0) /\ (read RAX s = word 0 ==> ok)`;;

let NC_REJECT = prove
 (`!pc stk m x program s ok.
    nc_env pc stk m x program s /\ read RIP s = word(pc+0x3cb)
    ==> nc_vm_path stk (nc_final pc ok) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  NC_HOP (SPEC `pc:num` NC_FAIL) "u" THEN STRIP_TAC THEN
  MATCH_MP_TAC NC_PATH_NOW THEN ASM_REWRITE_TAC[nc_final]);;
