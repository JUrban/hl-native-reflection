needs "../../proof/vm_pair.ml";;
needs "../../proof/vm_push.ml";;

let nc_unchanged = new_definition
 `nc_unchanged addr bytes_written s t <=>
    !base n. nonoverlapping (base,n) (addr,bytes_written) ==>
         nc_same_words n (nc_words base s) (nc_words base t)`;;

(* From a concrete write footprint to a statement about every unchanged
   subarray. Use the actual frame of each decoded block. *)
let nc_memory_frame th =
  let frame = rand(rand(concl(SPEC_ALL th))) in
  let region = find_term (fun tm -> is_comb tm && is_const(rator tm) && fst(dest_const(rator tm)) = "bytes") frame in
  let addr,n = dest_pair(rand region) in
  let tm = vsubst [frame,`frame:x86state->x86state->bool`;
                   addr,`addr:int64`; n,`size:num`]
     `!s t. frame s t ==> nc_unchanged addr size s t` in
  GEN_ALL(prove(tm,
    REWRITE_TAC[nc_unchanged;nc_same_words;nc_words;SOME_FLAGS;MAYCHANGE;SEQ_ID] THEN
    REWRITE_TAC[GSYM SEQ_ASSOC] THEN
    PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN CONV_TAC (TOP_DEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[ASSIGNS_THM;LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REPEAT STRIP_TAC THEN
    W(fun (asl,_) ->
      let ths = map snd asl in
      CONV_TAC(LAND_CONV(COMPONENTS_READ_OVER_WRITE_ORTHOGONAL_CONV
        (NONOVERLAPPING_DRIVERS ths,FILTER_CANONIZE_ASSUMPTIONS ths)))) THEN REFL_TAC));;

let NC_PUSH_KEEP = nc_memory_frame NC_PUSH;;
let NC_PAIR_KEEP = nc_memory_frame NC_PAIR_STORE;;
