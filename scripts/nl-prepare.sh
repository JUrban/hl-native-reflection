#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
kind=${1:-prepare}
case "$kind" in
    prepare) options=() ;;
    routes) options=(--routes) ;;
    *) exit 2 ;;
esac
log=build/nl-$kind.log
python3 scripts/nl_prepare.py "${options[@]}"
NC_BOOTSTRAP=0 NC_STOCK=1 scripts/hol.sh >"$log" 2>&1 <<HOL
needs "x86/proofs/base.ml";;
needs "../../proof/contract.ml";;
needs "../../proof/vm_prefix.ml";;
needs "../../proof/nl_v4.ml";;
needs "../../proof/nl_${kind}_test.ml";;
nc_${kind}_test ();;
HOL
if grep -aE '(^|# *)(Error|Exception)(:| in)|Parse error|Unbound (value|module)' "$log" ||
   ! grep -axE "(# *)?NC_${kind^^}_OK" "$log"; then
    tail -25 "$log"
    exit 1
fi
python3 scripts/nl_prepare.py "${options[@]}" "$log" >"build/nl-$kind.json"
