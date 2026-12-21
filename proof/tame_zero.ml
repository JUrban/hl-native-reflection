(* The bytecode theorem for the triangle case. Both native calls are
   kept as explicit premises until the final application. *)
needs "../../proof/tame_entry.ml";;
needs "../tame/hints0.ml";;

let tg_mk_nlist = nc_tg_list;;
needs "../tame/seed.ml";;

let nc_tg_arch graphs =
  mk_list (map (fun g -> mk_list(map nc_tg_list g,`:num list`)) graphs,
           `:(num list)list`);;
let nc_tg_hints hints =
  mk_list (map (fun (k,ph) -> mk_pair(nc_ix k,nc_tg_list ph)) hints,
           `:num#(num)list`);;
let tri_archive = new_definition
  (mk_eq(mk_var("tri_archive",`:((num list)list)list`),nc_tg_arch tg_arch_p0));;

let nc_tg_pair a b = list_mk_comb (`Cexp_pair`,[a;b]);;

let nc_walk_link p depth hints arch =
  let seed = tg_seed_thm p and sizes = tg_sizes_thm p in
  let fuel = nc_tg_list (replicate 0 depth) in
  let table = `[]:xtab` and weight = nc_ix (el p [0;2058;4819;7120]) in
  let stk = mk_list([mk_pair(rand(concl seed),mk_pair(table,weight))],`:xgt7`) in
  let th = SPECL [fuel;stk;hints;rand(concl sizes);arch] r_walk7 in
  let enc = CONV_RULE (LAND_CONV nc_tg_encode) th in
  let args = snd(strip_comb(lhand(concl enc))) in
  let a = nc_tg_pair (el 0 args) (el 1 args) in
  let b = nc_tg_pair (el 2 args) (nc_tg_pair (el 3 args) (el 4 args)) in
  let call = list_mk_comb (`nc_walk_fn`,[`tokens:cval`;a;b]) in
  let m,x,exec = nc_graph_check (nc_walk_template ()) call in
  let ok = REWRITE_RULE[nc_walk_fn;cexp_fst_def;cexp_snd_def;EXISTS_SIMP]
                       (UNDISCH exec) in
  let ok = CONV_RULE (LAND_CONV (RAND_CONV (fun _ -> enc))) ok in
  let nonzero = EQ_MP (SPEC (rand(rand(concl enc))) NC_WALK_ACCEPT) ok in
  let cover = SPECL [nc_ix p;arch;fuel;table;weight;hints] (UNDISCH NC_WALK_COVER) in
  let cover = CONV_RULE (LAND_CONV (PURE_REWRITE_CONV[seed;sizes])) cover in
  let fits = EQT_ELIM (NUM_LE_CONV(lhand(lhand(concl cover)))) in
  let result = MP cover (CONJ fits nonzero) in
  m,x,DISCH (concl tabprop18) (DISCH (lhand(concl exec)) result);;

let nc_zero_program =
  let m,x,cover = time (fun () ->
    nc_walk_link 0 256 (nc_tg_hints !tg_hints_p0) (rand(concl tri_archive))) () in
  let th = MATCH_MP CLASSIFY0 (REWRITE_RULE[GSYM tri_archive] (UNDISCH (UNDISCH cover))) in
  let result = DISCH (concl tabprop18) (DISCH (lhand(rand(concl cover))) th) in
  if hyp result <> [] then failwith "nc_zero_program: open";
  Printf.printf "NC_ZEROCHECK %d\n%!" m;
  fun () -> m,x,result;;
