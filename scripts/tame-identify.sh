#!/bin/bash
# Ordinary HOL Light. Equality of the two literal archives without enumeration.
set -euo pipefail
cd "$(dirname "$0")/.."
for p in 0 1 2 3; do
    python3 scripts/tame_plan.py "$p" --archive-only
done
cat build/tame/p{0,1,2,3}.archive | cmp - build/tame/complete.archive
log=build/tame/identify.log
loader='needs "../../proof/tame_all.ml";;
needs "../../proof/tame_original.ml";;'
if [[ ${1:-} == flyspeck ]]; then
    log=build/tame/identify-flyspeck.log
    loader='needs "../kepler/graph-setup.ml";;
needs "../../proof/kepler_graph.ml";;'
fi
{
cat <<'HOL'
use_file_raise_failure := true;;
needs "x86/proofs/base.ml";;
needs "../../proof/contract.ml";;
needs "../../proof/vm_template.ml";;
HOL
printf '%s\n' "$loader"
cat <<'HOL'
let nc_archives =
  let read p = nc_tg_archive (el p ["";"quad_archive";"pent_archive";"hex_archive"])
    ("../tame/p" ^ string_of_int p ^ ".archive") in
  let defs = tri_archive :: map read [1;2;3] in
  fun () -> defs;;
let NC_ARCHIVE_SPLIT = time nc_tg_identify (nc_archives ());;
let NC_TARGET = PURE_REWRITE_RULE[NC_ARCHIVE_SPLIT]
  (SPECL (map (lhand o concl) (nc_archives ())) NC_ALL_TAME);;
let goal = `!g. g IN PlaneGraphs /\ tame g
                ==> ?y. MEM y nc_flyspeck_archive /\ iso_fgraph (fgraph g) y` in
if hyp NC_TARGET = [] && aconv (funpow 4 rand (concl NC_TARGET)) goal
then (check_axioms(); print_endline "NC_ARCHIVE_OK");;
HOL
} | NC_STOCK=1 NC_BOOTSTRAP=0 scripts/hol.sh >"$log" 2>&1
if grep -aE '(^|# *)(Error|Exception)(:| in)|Parse error|Unbound (value|module)' "$log" ||
   ! grep -axE '(# *)?NC_ARCHIVE_OK' "$log"; then
    tail -25 "$log"
    exit 1
fi
tail -28 "$log"
sha256sum build/tame/p{0,1,2,3}.archive build/tame/complete.archive
