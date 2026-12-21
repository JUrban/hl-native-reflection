needs "../../proof/tame_job.ml";;
needs "../../proof/tame_pathcode.ml";;
needs "../../proof/tame_guess.ml";;

let nc_forest_encoder = nc_job_encoder r_checkforest7;;

let nc_forest_program advice depth job =
  let build args a b =
    let ws = advice (el 0 args) (el 1 args) (el 2 args) in
    let call = list_mk_comb (`nc_path_fn`,[`tokens:cval`;nc_tg_pair ws a;b]) in
    let m,x,exec = nc_graph_check (nc_path_template ()) call in
    m,x,exec,MP (nc_path_success (ws::args)) (UNDISCH exec) in
  nc_job_link r_checkforest7 nc_forest_encoder build
              NC_FOREST_BRANCH NC_FOREST_LEAF depth job;;

let nc_plain_path _ _ _ = nc_lit 0;;
