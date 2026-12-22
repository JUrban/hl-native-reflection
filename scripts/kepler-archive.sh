#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
log=build/kepler-archive.log
python3 scripts/kepler_archive.py
OCAMLRUNPARAM=l=256M NC_BOOTSTRAP=0 NC_STOCK=1 scripts/hol.sh >"$log" 2>&1 <<'HOL'
use_file_raise_failure := true;;
load_path := "../formal" :: !load_path;;
needs "arith_options.hl";;
Arith_options.base := 200;;
Arith_options.cached := true;;
needs "arith/arith_num.hl";;
#directory "../tame";;
#load "archive_data.cmo";;
module Archive_all = Archive_data.Archive_all;;
needs "../tame/lp_terms.ml";;
needs "../../proof/kepler_lists.ml";;
let () =
  let original = dest_list (rand (concl Nc_archive_terms.archive_const_def)) in
  let compare_graph (_,_,g) tm =
    if nc_lp_graph_term g <> tm then failwith "graph term mismatch" in
  List.iter2 compare_graph Nc_archive_terms.archive_list original;
  if length original <> 19715 then failwith "archive length";
  print_endline "NC_LP_LISTS_OK 19715";;
needs "../../proof/kepler_archive.ml";;
let NC_LP_ARCHIVE = time (nc_lp_archive_eq Nc_archive_terms.archive_const_def)
  (Nc_archive_terms.nc_flyspeck_archive());;
let () =
  check_axioms();
  if length Nc_archive_terms.archive_const_ids <> 19715 ||
     hyp NC_LP_ARCHIVE <> [] ||
     concl NC_LP_ARCHIVE <> `tame_archive_lists = nc_flyspeck_archive`
  then failwith "archive equality";
  print_endline "NC_LP_ARCHIVE_OK 19715";;
HOL
if grep -aE '(^|# *)(Error|Exception)(:| in)|Parse error|Unbound (value|module)' "$log" ||
   ! grep -axE '(# *)?NC_LP_LISTS_OK 19715' "$log" ||
   ! grep -axE '(# *)?NC_LP_ARCHIVE_OK 19715' "$log"; then
    tail -25 "$log"
    exit 1
fi
