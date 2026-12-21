needs "../../proof/tame_join.ml";;
needs "../../proof/tame_encode.ml";;

let nc_tg_jobs file =
  let fields c s = if s = "" then [] else String.split_on_char c s in
  let numbers s = map int_of_string (fields ' ' s) in
  let rec pairs = function
  | [] -> []
  | i::n::t when i >= 0 && n >= 0 -> (i,n)::pairs t
  | _ -> failwith "nc_tg_jobs: path" in
  let hint s = match numbers s with
    | i::vs -> i,vs | _ -> failwith "nc_tg_jobs: hint" in
  let graph s = map numbers (fields ',' s) in
  let f = Stdlib.open_in file in
  let rec read acc = match input_line f with
    | exception End_of_file -> rev acc
    | header ->
        match numbers header with
        | p::branch::estimate::path when branch = 0 || branch = 1 ->
            let hs = map hint (fields '|' (input_line f)) in
            let arch = map graph (fields '|' (input_line f)) in
            read ((p,branch = 1,estimate,pairs path,hs,arch)::acc)
        | _ -> failwith "nc_tg_jobs: header" in
  Fun.protect ~finally:(fun () -> Stdlib.close_in f) (fun () -> read []);;

let nc_tg_path path = mk_list(map (fun (i,n) -> mk_pair(nc_ix i,nc_ix n)) path,`:num#num`);;

let nc_tg_stk p =
  let seed = tg_seed_thm p in
  let table = `[]:xtab` and weight = nc_ix (el p [0;2058;4819;7120]) in
  mk_list([mk_pair(rand(concl seed),mk_pair(table,weight))],`:xgt7`);;

let nc_job_link refine encode build split leaf depth (p,branch,_,path,hints,archive) =
  let root = nc_tg_stk p and sizes = tg_sizes_thm p in
  let flag = if branch then `T` else `F` in
  let fuel = nc_tg_list (if branch then [] else replicate 0 depth) in
  let adr = nc_tg_path path and hs = nc_job_hints hints and arch = nc_job_arch archive in
  let th = SPECL [adr;root;rand(concl sizes);flag;fuel;hs;arch] refine in
  let enc = CONV_RULE (LAND_CONV encode) th in
  let args = snd(strip_comb(lhand(concl enc))) in
  let left,right = chop_list 4 args in
  let a = end_itlist nc_tg_pair left
  and b = end_itlist nc_tg_pair right in
  let m,x,exec,ok = build args a b in
  let checked = EQ_MP (SPEC (rand(rand(concl enc))) EN_BOOL_TRUE)
                      (TRANS (SYM enc) ok) in
  let specialize rule args =
    SPECL args (PURE_REWRITE_RULE[sizes] (SPEC (nc_ix p) (UNDISCH rule))) in
  let lemma = if branch then specialize split [adr;root]
              else specialize leaf [adr;root;hs;fuel;arch] in
  let fits = EQT_ELIM (NUM_LE_CONV(lhand(concl lemma))) in
  let result = MP (MP lemma fits) checked in
  let proof = DISCH (concl tabprop18) (DISCH (lhand(concl exec)) result) in
  if hyp proof <> [] then failwith "nc_job_program: open";
  m,x,proof;;

let nc_job_program =
  let build args a b =
    let call = list_mk_comb (`nc_part_fn`,[`tokens:cval`;a;b]) in
    let m,x,exec = nc_graph_check (nc_part_template ()) call in
    m,x,exec,MP (nc_job_success args) (UNDISCH exec) in
  nc_job_link r_checkpart7 nc_data_encoder build NC_PART_BRANCH NC_PART_LEAF 256;;
