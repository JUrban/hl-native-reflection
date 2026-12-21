#!/bin/bash
# Replay real analysis, V4 certificate soundness and the sample program in
# the same HOL development. This test never loads the kernel extension.
set -euo pipefail
cd "$(dirname "$0")/.."
log=build/nl-proof.log
NC_BOOTSTRAP=0 NC_STOCK=1 scripts/hol.sh >"$log" 2>&1 <<'HOL'
needs "x86/proofs/base.ml";;
needs "../../proof/contract.ml";;
needs "../../proof/vm_code.ml";;
needs "../../proof/vm_storage.ml";;
needs "../../proof/vm_long.ml";;
needs "../../proof/vm_prefix.ml";;
needs "../../proof/nl_v4.ml";;
needs "../../proof/nl_sample.ml";;
check_axioms();;
if hyp NL_CERT_SOUND_V4 = [] && hyp(nc_sample_proof ()) = [] then print_endline "NC_NL_READY";;
HOL
if grep -aE '(^|# *)(Error|Exception)(:| in)|Parse error|Unbound (value|module)' "$log" ||
   ! grep -aEx '(# *)?NC_NL_READY' "$log"; then
    tail -20 "$log"
    exit 1
fi
grep '^NC_.*WORDS' "$log"
sha256sum build/vm.bin build/sample.vm
