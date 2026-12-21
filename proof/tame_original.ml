(* Read the third component of every entry, as in good_list_archive.hl.
   The small session uses standard HOL numerals throughout. *)
needs "../../proof/tame_archive.ml";;

let nc_flyspeck_archive =
  let def = lazy (nc_tg_archive "nc_flyspeck_archive" "../tame/complete.archive") in
  fun () -> Lazy.force def;;

let NC_ARCH_APP_ZERO = prove
 (`APPEND ([]:((num list)list)list) z = z`, REWRITE_TAC[APPEND]);;

let NC_ARCH_APP_SUC = prove
 (`APPEND (CONS (g:(num list)list) t) z = CONS g (APPEND t z)`, REWRITE_TAC[APPEND]);;

let nc_tg_append left right =
  let tail = rand(concl right) in
  let sub = [tail,`z:((num list)list)list`] in
  let rec go l =
    if is_const l then INST sub NC_ARCH_APP_ZERO else
    let h,t = dest_cons l in
    let step = INST ((h,`g:(num list)list`)::(t,`t:((num list)list)list`)::sub)
                    NC_ARCH_APP_SUC in
    TRANS step (AP_TERM (rator l) (go t)) in
  let app = `APPEND:((num list)list)list->((num list)list)list->((num list)list)list` in
  TRANS (MK_COMB (AP_TERM app left,right)) (go (rand(concl left)));;

let nc_tg_identify defs =
  let combined = end_itlist nc_tg_append defs in
  let result = TRANS combined (SYM(nc_flyspeck_archive ())) in
  if hyp result <> [] then failwith "nc_tg_identify: open";
  result;;
