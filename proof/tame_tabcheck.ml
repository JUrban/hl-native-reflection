needs "../../proof/tame_compile.ml";;

let nc_tab_fn = new_definition
 `nc_tab_fn (tok:cval) l cnt = c_tabms l cnt`;;

let nc_tg_list l = mk_list(map mk_small_numeral l,`:num`);;
let nc_tg_encode = PURE_REWRITE_CONV[P_LIST;P_PAIR;P_BOOL;P_OPT];;

let nc_table_link () =
  let l = nc_tg_list (map (fun _ -> 0) (1--16)) and cnt = nc_tg_list [0;0;0] in
  let th = CONV_RULE (LAND_CONV nc_tg_encode) (SPECL [l;cnt] r_tabms) in
  let args = snd(strip_comb(lhand(concl th))) in
  let call = list_mk_comb (`nc_tab_fn`,`tokens:cval`::args) in
  let m,p,exec = nc_graph_check (nc_tame_compile nc_tab_fn) call in
  let success = REWRITE_RULE[nc_tab_fn;EXISTS_SIMP] (UNDISCH exec) in
  let ok = REWRITE_RULE[EN_BOOL_TRUE] (TRANS (SYM th) success) in
  let table = MATCH_MP TABPROP_FROM_RUN ok in
  let result = CONV_RULE (RAND_CONV (LAND_CONV (REWRITE_CONV[LENGTH])
                          THENC NUM_REDUCE_CONV)) table in
  if not(aconv (concl result) `tabprop 18`) then failwith "nc_table_link";
  m,p,DISCH (lhand(concl exec)) result;;
