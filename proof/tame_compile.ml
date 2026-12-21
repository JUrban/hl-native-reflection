(* The primitive interpreter can compare numbers directly. Arbitrary
   graph data also need structural equality of pairs. *)
needs "../../proof/tame_table.ml";;
needs "../../proof/vm_template.ml";;

let nc_equal = new_definition `nc_equal x y = Cexp_eq x y`;;

let NC_EQUAL_CODE = prove
 (`!x y. nc_equal x y =
      Cexp_if (Cexp_ispair x)
        (Cexp_if (Cexp_ispair y)
          (Cexp_if (nc_equal (Cexp_fst x) (Cexp_fst y))
                   (nc_equal (Cexp_snd x) (Cexp_snd y)) (Cexp_num 0))
          (Cexp_num 0))
        (Cexp_eq x y)`,
  MATCH_MP_TAC cval_INDUCT THEN CONJ_TAC THENL
   [REWRITE_TAC[nc_equal;cexp_ispair_def;cexp_if_def];
    GEN_TAC THEN GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC cval_INDUCT THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[nc_equal;cexp_eq_def;cexp_ispair_def;
      cexp_snd_def;cexp_fst_def;cexp_if_def;distinctness "cval"; injectivity "cval"] THEN
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[cexp_if_def] THEN ASM_MESON_TAC[]]);;

let nc_tame_with compile extra top =
  let head th = fst(strip_comb(lhand(concl(SPEC_ALL th)))) in
  let rec select wanted = function
  | [] -> []
  | th::rest when mem (head th) wanted ->
      let sub = find_terms is_const (rand(concl(SPEC_ALL th))) in
      th::select (union sub wanted) rest
  | _::rest -> select wanted rest in
  let eqs = rev(select [head top] (top::(extra @ !tg_eqs))) in
  let translated = SPEC_ALL NC_EQUAL_CODE ::
      map (fun th -> REWRITE_RULE[GSYM nc_equal] (SPEC_ALL th)) eqs in
  let add th state =
    Printf.printf "NC_GRAPH_COMPILE %d %s\n%!" (fst state) (fst(dest_const(head th)));
    compile state th in
  let code = time (rev_itlist add translated) (1,[]) in
  Printf.printf "NC_GRAPH_WORDS %d\n%!" (fst code);
  nc_template (time nc_prefix code);;

let nc_tame_compile = nc_tame_with nc_compile_one [];;

let nc_graph_check p tm =
  let size,x,exec = nc_literal_instance p tm in
  size,x,exec;;
