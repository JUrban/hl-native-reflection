#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
log=build/nl-many.log
python3 scripts/nl_many.py
NC_FLEET=1 NC_STOCK=0 NC_BOOTSTRAP=0 scripts/hol.sh >"$log" 2>&1 <<'HOL'
needs "x86/proofs/base.ml";;
needs "../../proof/contract.ml";;
print_endline ("NC_PIN "^x86_pin());;
needs "../../proof/vm_native.ml";;
needs "../../proof/vm_template.ml";;
needs "../../proof/vm_divrem.ml";;
needs "../../proof/nl_v4.ml";;
needs "../../proof/nl_prefix.ml";;
needs "../../proof/nl_many_test.ml";;
let get_result = let th = nc_many_test () in fun () -> th;;
needs "../../proof/nl_shared_test.ml";;
nc_compare_loaders ();;
HOL
if grep -aE '(^|# *)(Error|Exception)(:| in)|Parse error|Unbound (value|module)' "$log" ||
   ! grep -axF "# NC_PIN $(cat kernel/bootstrap.sha256)" "$log" ||
   ! grep -aEx '(# *)?NC_LOADERS_OK' "$log" ||
   ! grep -aEx '(# *)?NC_MANY_OK' "$log"; then
    tail -25 "$log"
    exit 1
fi
grep -aE '^(# *)?NC_(MANY|LOADERS)' "$log"
python3 scripts/nl_many_report.py "$log" >build/nl-many.json
grep -aE '^NC_LOADERS ' "$log" >build/nl-loaders.txt
sha256sum build/vm.bin build/nl-many.json
