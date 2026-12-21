#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
log=build/lp-proof.log
NC_BOOTSTRAP=0 NC_STOCK=1 scripts/hol.sh >"$log" 2>&1 <<'HOL'
needs "../../proof/lp.ml";;
if hyp NC_LP_REFUTES = [] then (check_axioms(); print_endline "NC_LP_READY");;
HOL
if grep -aE '(^|# *)(Error|Exception)(:| in)|Parse error|Unbound (value|module)' "$log" ||
   ! grep -aEx '(# *)?NC_LP_READY' "$log"; then
    tail -20 "$log"
    exit 1
fi
