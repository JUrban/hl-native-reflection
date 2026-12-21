#!/bin/bash
# Stock HOL Light. No saved state and no machine observations.
set -euo pipefail
cd "$(dirname "$0")/.."
log=build/nl-source-proof.log
NC_BOOTSTRAP=0 NC_STOCK=1 scripts/hol.sh >"$log" 2>&1 <<'HOL'
needs "x86/proofs/base.ml";;
needs "../../proof/contract.ml";;
needs "../../proof/vm_prefix.ml";;
needs "../../proof/nl_v4.ml";;
needs "../../proof/nl_prefix.ml";;
needs "../../proof/nl_link.ml";;
needs "../../proof/vm_export.ml";;
check_axioms();;
let nc_source_example () =
  let src = nl_prepare_source "prep-8631418063" in
  let size,bits,th = nc_v4_link src 0 in
  if hyp th <> [] || not (aconv (rand(concl th)) (hd src.nl_cases))
    then failwith "source check failed";
  nc_export_program "../source.vm" size bits;
  Printf.printf "NC_SOURCE_WORDS %d\n" size;
  print_term (rand(concl th)); print_newline();
  print_endline "NC_SOURCE_READY";;
time nc_source_example ();;
HOL
if grep -aE '(^|# *)(Error|Exception)(:| in)|Parse error|Unbound (value|module)' "$log" ||
   ! grep -aEx '(# *)?NC_SOURCE_READY' "$log"; then
    tail -20 "$log"
    exit 1
fi
tail -15 "$log"
sha256sum build/source.vm
