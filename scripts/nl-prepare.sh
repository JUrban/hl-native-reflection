#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
log=build/nl-prepare.log
python3 scripts/nl_prepare.py
NC_BOOTSTRAP=0 NC_STOCK=1 scripts/hol.sh >"$log" 2>&1 <<'HOL'
needs "x86/proofs/base.ml";;
needs "../../proof/contract.ml";;
needs "../../proof/vm_prefix.ml";;
needs "../../proof/nl_v4.ml";;
needs "../../proof/nl_prepare_test.ml";;
nc_prepare_test ();;
HOL
if grep -aE '(^|# *)(Error|Exception)(:| in)|Parse error|Unbound (value|module)' "$log" ||
   ! grep -axE '(# *)?NC_PREPARE_OK' "$log"; then
    tail -25 "$log"
    exit 1
fi
python3 scripts/nl_prepare.py "$log" >build/nl-prepare.json
