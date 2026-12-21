#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
log=build/vm-proof.log
NC_BOOTSTRAP=0 NC_STOCK=1 scripts/hol.sh >"$log" 2>&1 <<'HOL'
needs "x86/proofs/base.ml";;
needs "../../proof/contract.ml";;
needs "../../proof/observe.ml";;
needs "../../proof/vm_machine.ml";;
check_axioms();;
if hyp NC_VM_MACHINE = [] then print_endline "NC_VM_READY";;
HOL
if grep -aE '(^|# *)(Error|Exception)(:| in)|Parse error|Unbound (value|module)' "$log" ||
   ! grep -aEx '(# *)?NC_VM_READY' "$log"; then
    tail -20 "$log"
    exit 1
fi
sha256sum build/vm.bin
