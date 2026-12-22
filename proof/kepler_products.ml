(* Bounded cache of closed multiplication theorems for the LP verifier.
   A key collision evicts an entry. Reuse requires equality with the
   entire left side of the theorem, including the operator and types. *)
let nc_lp_product, nc_lp_cache, nc_lp_stats =
  let table = ref [||] and hits = ref 0 and misses = ref 0 in
  let rec mix seed = function
    | Comb(Const(name,_),t) -> mix (Hashtbl.seeded_hash seed name) t
    | _ -> seed in
  let init bits =
    if bits < 0 || bits > 23 then invalid_arg "nc_lp_cache";
    table := if bits = 0 then [||] else Array.make (1 lsl bits) TRUTH;
    hits := 0; misses := 0 in
  let mul tm =
    let a = !table in
    if Array.length a = 0 then Arith_int.my_real_int_mul_conv tm else
    let i = mix (mix 0 (lhand tm)) (rand tm) land (Array.length a - 1) in
    let th = a.(i) in
    if th != TRUTH && lhand(concl th) = tm then (incr hits; th) else
    let th = Arith_int.my_real_int_mul_conv tm in
    if hyp th <> [] then failwith "LP product hypotheses";
    a.(i) <- th; incr misses; th in
  mul,init,(fun () -> !hits,!misses);;
