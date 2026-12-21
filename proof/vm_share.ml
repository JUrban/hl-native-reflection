(* Share repeated paths through the input pairs and repeated large
   constants. A proposed let-chain is accepted only after ordinary
   let-conversion recovers the original right-hand side. *)
needs "../../proof/vm_direct.ml";;

let nc_share_fields eq =
  let lhs,body = dest_eq(concl eq) in
  let f,params = strip_comb lhs in
  (* A binding kept across a recursive call consumes one slot per
     recursion level. Leave these frames unchanged. *)
  if free_in f body then eq else
  let rec depth n t =
    if mem t params then n
    else if is_comb t && (rator t = `Cexp_fst` || rator t = `Cexp_snd`) then
      depth (n+1) (rand t)
    else 0 in
  let weight t =
    if is_comb t && rator t = `Cexp_num` && is_numeral(rand t) &&
       dest_numeral(rand t) >=/ Num.num_of_int (1 lsl 32) then 1
    else depth 0 t in
  let rec collect t acc =
    if is_comb t then
      let acc = collect (rand t) (collect (rator t) acc) in
      let k = weight t in if k > 0 then (k,t)::acc else acc
    else if is_abs t then collect (snd(dest_abs t)) acc
    else acc in
  let candidates = List.sort (fun (k,a) (j,b) ->
    if k = j then compare a b else compare j k) (collect body []) in
  let rec twice = function
    | [] -> []
    | h::k::rest when h = k ->
        let rec skip = function a::xs when a = h -> skip xs | xs -> xs in
        snd h::twice (skip rest)
    | _::rest -> twice rest in
  let bind u (tm,n) =
    let v = genvar `:cval` in
    let body = subst [v,u] tm in
    if not(free_in v body) then tm,n else
    mk_let([v,u],body),n+1 in
  let tm,n = rev_itlist bind (twice candidates) (body,0) in
  let rec expand i tm =
    if i = 0 then REFL tm else
    let th = let_CONV tm in TRANS th (expand (i-1) (rand(concl th))) in
  if n = 0 then eq else TRANS eq (SYM(expand n tm));;
