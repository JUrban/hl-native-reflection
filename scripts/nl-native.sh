#!/bin/bash
# Rebuild the program proof and the source goals before enabling X86_RUN.
set -euo pipefail
cd "$(dirname "$0")/.."
log=build/nl-native.log
NC_BOOTSTRAP=0 NC_STOCK=0 scripts/hol.sh >"$log" 2>&1 <<'HOL'
needs "x86/proofs/base.ml";;
needs "../../proof/contract.ml";;
print_endline ("NC_PIN "^x86_pin());;
needs "../../proof/vm_native.ml";;
needs "../../proof/vm_prefix.ml";;
needs "../../proof/nl_v4.ml";;
needs "../../proof/nl_prefix.ml";;
needs "../../proof/nl_native.ml";;
let proved_cases = nc_examples nc_v4_link;;
HOL
if grep -aE '(^|# *)(Error|Exception)(:| in)|Parse error|Unbound (value|module)' "$log" ||
   ! grep -axF "# NC_PIN $(cat kernel/bootstrap.sha256)" "$log" ||
   ! grep -aEx '(# *)?NC_FAMILY_READY' "$log"; then
    tail -20 "$log"
    exit 1
fi
grep -aE '^(# *)?NC_(PROVED|CASES|REFUSED)' "$log"
sha256sum build/vm.bin
