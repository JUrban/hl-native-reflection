#!/bin/bash
# Time one extended session and export the exact program, data and PC ranges.
set -euo pipefail
cd "$(dirname "$0")/.."
prefix=$1
case "$prefix" in
    profile) impl=wide; extra='' ;;
    direct) impl=direct; extra='needs "../../proof/nl_direct.ml";;' ;;
    fields) impl=fields; extra='needs "../../proof/nl_fields.ml";;' ;;
    *) exit 2 ;;
esac
log=build/nl-$prefix.log
PYTHONPATH=scripts python3 - <<'PY'
import csv
from pathlib import Path
from nl_jobs import build, job, example, family
with (build / 'corpus.tsv').open() as f:
    rows = list(csv.DictReader(f, delimiter='\t'))
(build/'profile.tsv').write_text(''.join(job(rows[i]) for i in example + family + [16608]))
code = Path("kernel/run.ml.inc").read_text()
pack = code[code.index("  let nc_pack "):code.index("  let nc_unpack ")].rstrip()
(build / "measure_pack.ml").write_text("let nc_fail = failwith;;\n" + pack + ";;\n")
PY
NC_FLEET=1 NC_STOCK=0 NC_BOOTSTRAP=0 scripts/hol.sh >"$log" 2>&1 <<HOL
needs "x86/proofs/base.ml";;
needs "../../proof/contract.ml";;
print_endline ("NC_PIN "^x86_pin());;
needs "../../proof/vm_native.ml";;
needs "../../proof/vm_template.ml";;
needs "../../proof/vm_divrem.ml";;
needs "../../proof/nl_v4.ml";;
needs "../../proof/nl_prefix.ml";;
needs "../../proof/nl_profile.ml";;
$extra
nc_profile_inputs "$prefix" nc_${impl}_template;;
nc_export_map "$prefix" nc_${impl}_jets;;
needs "../measure_pack.ml";;
needs "../../scripts/pack_profile.ml";;
nc_pack_profile "$prefix";;
print_endline "NC_MAP_DONE";;
HOL
if grep -aE '(^|# *)(Error|Exception)(:| in)|Parse error|Unbound (value|module)' "$log" ||
   ! grep -axF "# NC_PIN $(cat kernel/bootstrap.sha256)" "$log" ||
   ! grep -aEx '(# *)?NC_PROFILE_OK' "$log" ||
   ! grep -aEx '(# *)?NC_MAP_DONE' "$log"; then
    tail -25 "$log"
    exit 1
fi
grep -aE '^(# *)?NC_PRICE' "$log"
