needs "../../proof/vm_memory.ml";;

(* Put an effective address with a negative 32-bit displacement into the
   form (base + cursor) + byte offset. The rewrite is inside the state
   update, before establishing non-overlap with the program. *)
let nc_store_address base slot =
  let c = mk_numeral (pow2 64 -/ Num.num_of_int(base-slot))
  and b = mk_small_numeral base and k = mk_small_numeral slot in
  let neg = prove(subst [c,`u:num`;mk_small_numeral(base-slot),`w:num`]
     `word u:int64 = word_neg(word w)`, CONV_TAC WORD_REDUCE_CONV) in
  let th = prove(subst [c,`u:num`;b,`base:num`;k,`k:num`]
      `!stk off. word_add stk (word(1*off+u)):int64 =
          word_add (word_add (word_sub stk (word base)) (word off)) (word k)`,
      REPEAT GEN_TAC THEN REWRITE_TAC[WORD_ADD;MULT_CLAUSES;neg] THEN
      CONV_TAC WORD_RULE) in
  REWRITE_RULE[WORD_ADD_0] th;;

let NC_STORE_STEPS base i j =
  let rules = map (fun k -> nc_store_address base (8*k)) (0--(j-i)) in
  let step = GEN_STEP_TAC X86_BASIC_STEP_TAC
    (GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) rules)
    bytes_loaded_update (fun _ _ -> ()) in
  let single = GEN_SINGLE_STEP_TAC (GEN_VERBOSE_STEP_TAC step) DISCARD_OLDSTATE_TAC in
  MAP_EVERY (fun k -> single NC_VM_EXEC ("s" ^ string_of_int k)) (i--j);;
