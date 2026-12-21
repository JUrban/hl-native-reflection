needs "../../proof/tame_rejoin.ml";;


let nc_tg_archive name file =
  let f = Stdlib.open_in file in
  let graph line = map (fun face -> map int_of_string
    (String.split_on_char ' ' face)) (String.split_on_char ',' line) in
  let rec read acc = match input_line f with
    | exception End_of_file -> rev acc
    | text -> read (graph text::acc) in
  let graphs = Fun.protect ~finally:(fun () -> Stdlib.close_in f) (fun () -> read []) in
  new_definition(mk_eq(mk_var(name,`:((num list)list)list`),nc_job_arch graphs));;

let NC_ARCHIVE_ALL = prove
 (`!l:((num list)list)list. ALL (\g. MEM g l) l`,REWRITE_TAC[GSYM ALL_MEM]);;

let NC_ARCHIVE_CONS = prove
 (`!(prop:((num list)list)->bool) h t.
    ALL prop (CONS h t) <=> prop h /\ ALL prop t`,
  REWRITE_TAC[ALL]);;

let NC_ARCHIVE_INIT = prove (`!prop:((num list)list)->bool. ALL prop []`, REWRITE_TAC[ALL]);;

let NC_ARCHIVE_MORE = prove
 (`!(prop:((num list)list)->bool) h t.
    prop h ==> ALL prop t ==> ALL prop (CONS h t)`, SIMP_TAC[ALL]);;

let NC_ARCHIVE_SUB = prove
 (`!l t:((num list)list)list. ALL (\g. MEM g l) t ==> !y. MEM y t ==> MEM y l`,
  REWRITE_TAC[GSYM ALL_MEM]);;

let NC_ARCHIVE_HEAD,NC_ARCHIVE_TAIL =
  let step = UNDISCH(fst(EQ_IMP_RULE(SPEC_ALL NC_ARCHIVE_CONS))) in
  DISCH_ALL(CONJUNCT1 step),DISCH_ALL(CONJUNCT2 step);;

let nc_tg_inclusions def =
  let arch = lhand(concl def) in
  let key g = map (map dest_small_numeral o dest_list) (dest_list g) in
  let pool = Hashtbl.create 16001 in
  (* Share the long literal tail throughout. Matching against it at each
     iteration would repeatedly traverse the entire remaining archive. *)
  let rec index th =
    let l = rand(concl th) in
    if not (is_const l) then
      let h,t = dest_cons l in
      let inst = [lhand(concl th),`prop:((num list)list)->bool`;
                  h,`h:(num list)list`;
                  t,`t:((num list)list)list`] in
      let step rule = MP (INST inst rule) th in
      Hashtbl.replace pool (key h) (step NC_ARCHIVE_HEAD);
      index (step NC_ARCHIVE_TAIL) in
  let all = CONV_RULE (RAND_CONV(REWR_CONV def)) (SPEC arch NC_ARCHIVE_ALL) in
  index all;
  let prop = lhand(concl all) in
  let init = SPEC prop NC_ARCHIVE_INIT in
  let cons h (l,proof) =
    let member = Hashtbl.find pool (key h) in
    let inst = [prop,`prop:((num list)list)->bool`;h,`h:(num list)list`;
                l,`t:((num list)list)list`] in
    let step = INST inst (SPEC_ALL NC_ARCHIVE_MORE) in
    mk_cons h l,MP (MP step member) proof in
  fun local ->
    let all = snd (itlist cons (dest_list local) (`[]:((num list)list)list`,init)) in
    MP (SPECL [arch;local] NC_ARCHIVE_SUB) all;;
