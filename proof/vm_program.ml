needs "../../proof/vm_pack.ml";;

let NC_VM_MAIN = prove
 (`!pr n pc last t x.
     pr 0 = (1,0,0,0,pc) /\
     pr last = (0,0,0,0,0) /\
     nc_block pr n pc [t] last [x;t]
     ==> nc_run pr n 0 [t] ==> x = Cexp_num 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (SPECL [`pr:num->num#num#num#num#num`;`n:num`;
                       `last:num`;`x:cval`;`[t:cval]`] NC_BLOCK_HALT) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `n:num` o REWRITE_RULE[nc_block] o
                 check (is_const o fst o strip_comb o concl)) THEN
  REWRITE_TAC[LE_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC (SPECL [`pr:num->num#num#num#num#num`;`n:num`;`0`;
                 `[t:cval]`;`pc:num`] NC_BLOCK_JUMP) THEN
  ASM_SIMP_TAC[nc_block; LE_REFL] THEN MESON_TAC[LE_REFL]);;

let nc_main (entry,library) input tm =
  if entry < 1 || not(is_var input && type_of input = `:cval`) ||
     not(subset (frees tm) [input])
  then failwith "nc_main: bad entry, input or free variables";
  let calls = map (fun (c,(pos,th)) -> c,(pos,SPEC nc_time (ASSUME (concl th))))
                  library in
  let size,emit = nc_plan calls tm in
  let code = INST [`[]:cval list`,nc_rest] (emit entry [input]) in
  let final = entry+size in
  let rule = SPECL [nc_pr;nc_time;nc_ix entry;nc_ix final;input;tm] NC_VM_MAIN in
  let jump,t = dest_conj (lhand(concl rule)) in
  let main = MP rule (CONJ (ASSUME jump) (CONJ (ASSUME (lhand t)) code)) in
  let th = GENL [nc_time;input] (nc_link library main) in
  let a,closed = nc_image (final+1) th in
  final+1,a,closed;;
