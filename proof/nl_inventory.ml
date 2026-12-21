(* A diagnostic after CONJ. Recover the leaves using ordinary HOL rules,
   preserving multiplicities. These printed digests play no role in proofs. *)
let nc_print_joined th =
  if hyp th <> [] then failwith "nc_print_joined: hypotheses";
  let before = length(x86_log()) in
  let rec leaves pos t =
    if is_conj (concl t) then
      let l,r = CONJ_PAIR t in leaves (leaves pos l) r
    else (
      let digest = Digest.to_hex(Digest.string(string_of_thm t)) in
      Printf.printf "NC_JOINED_LEAF %d %s\n" pos digest;
      pos+1) in
  let count = leaves 0 th in
  if before <> length(x86_log()) then failwith "nc_print_joined: observations";
  Printf.printf "NC_JOINED_TOTAL %d\n%!" count;;
