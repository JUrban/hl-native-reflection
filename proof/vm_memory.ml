needs "../../proof/vm_alu.ml";;

(* stk is the stack pointer after the six callee-save pushes. *)
let nc_hp = new_definition
 `nc_hp (stk:int64) = word_sub stk (word 67108816)`;;

let nc_vp = new_definition
 `nc_vp (stk:int64) = word_sub stk (word 16777216)`;;

let nc_words = new_definition
 `nc_words (base:int64) (s:x86state) i =
     read (memory :> bytes64 (word_add base (word i))) s`;;

let nc_select = new_definition
 `nc_select ip f <=>
    !pc stk n x a b h.
    nc_repr h n x a b ==>
    ensures x86
      (\s. bytes_loaded s (word pc) nc_vm_mc /\ read RIP s = word(pc+ip) /\
           read RSP s = stk /\ read RAX s = a /\ read RDX s = b /\
           nc_words (nc_hp stk) s = h)
      (\s. read RIP s = word(pc+0x392) /\ nc_repr h n (f x) (read RAX s) (read RDX s))
      (MAYCHANGE [RIP; RAX; RDX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let NC_REPR_CASES = prove
 (`!x h n a b. nc_repr h n x a b ==>
     (if b = nc_pair_tag then
       ?y z. x = Cexp_pair y z /\ val a + 32 <= n /\
             nc_repr h (val a) y (h (val a)) (h (val a + 8)) /\
             nc_repr h (val a) z (h (val a + 16)) (h (val a + 24))
      else x = Cexp_num(nc_num a b))`,
  MATCH_MP_TAC cval_INDUCT THEN REWRITE_TAC[nc_repr; nc_num] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
