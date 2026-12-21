needs "../../proof/vm_machine.ml";;
needs "../../proof/apply.ml";;

let nc_vm_program m n =
  let th = SPECL (map mk_small_numeral [m;n]) NC_VM_MACHINE in
  let fits = EQT_ELIM (NUM_REDUCE_CONV (lhand (concl th))) in
  REWRITE_RULE[nc_vm_mc;nc_accept] (MP th fits);;

(* The first token in a certificate goes in the high limb. The interpreter
   reads the low limb first and conses each pair onto its accumulated list. *)
let nc_token_input tokens =
  let zero = mk_const("_0",[]) and tag = mk_const("NUMERAL",[]) in
  let b0 = mk_const("BIT0",[]) and b1 = mk_const("BIT1",[]) in
  let v = ref zero in
  List.iter (fun k ->
     if k < -6 || k > 2147483647 then failwith "nc_token_input";
     let u = (if k < 0 then 1 - 2*k else 2*k) in
     for i = 63 downto 0 do
       if i < 32 && (u lsr i) land 1 <> 0 then v := mk_comb(b1,!v)
       else if !v != zero then v := mk_comb(b0,!v)
     done) tokens;
  mk_comb(tag,!v);;

let nc_vm_run m program tokens =
  let th = nc_vm_program m (length tokens) in
  nc_apply th program (nc_token_input tokens);;
