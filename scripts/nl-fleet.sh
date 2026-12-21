#!/bin/bash
# Proofs in the child sessions remain local. The parent checks the library,
# the examples and the exceptional source proofs.
set -euo pipefail
cd "$(dirname "$0")/.."
workers=$1
out=$2
[[ $workers =~ ^[1-9][0-9]*$ && $out =~ ^[A-Za-z0-9_-]+$ ]]
dir=build/$out
log=$dir/replay.log
python3 scripts/nl_jobs.py
python3 scripts/nl_extra.py
python3 scripts/nl_batch.py "$dir"
NC_FLEET=1 NC_STOCK=0 NC_BOOTSTRAP=0 scripts/hol.sh >"$log" 2>&1 <<HOL
needs "x86/proofs/base.ml";;
needs "../../proof/contract.ml";;
print_endline ("NC_PIN "^x86_pin());;
needs "../../proof/vm_native.ml";;
needs "../../proof/vm_template.ml";;
needs "../../proof/vm_divrem.ml";;
check_axioms();;
needs "../../proof/nl_v4.ml";;
needs "../../proof/nl_prefix.ml";;
needs "../../proof/nl_batch.ml";;
let nc_family = nc_examples nc_fast_link;;
nc_parallel $workers "../$out";;
needs "../../proof/nl_extra.ml";;
let nc_special_proofs () =
  let before = length(x86_runs()) in
  let legacy = nc_aux_run "../legacy.tsv" in
  if length(x86_runs()) <> before then failwith "legacy observations";
  set_x86_run true;
  let arc = nc_aux_run "../v4arc.tsv" in
  let sharp = nc_aux_run "../v4sharp.tsv" in
  set_x86_run false;
  check_axioms();
  if map length [legacy;arc;sharp] <> [51;4;5] || length(x86_runs()) <> before + 22
  then failwith "special case count";
  print_endline "NC_EXTRAS_READY";
  legacy @ arc @ sharp;;
let nc_others = nc_special_proofs ();;
HOL
if grep -aE '(^|# *)(Error|Exception)(:| in)|Parse error|Unbound (value|module)' "$log" ||
   ! grep -axF "# NC_PIN $(cat kernel/bootstrap.sha256)" "$log" ||
   ! grep -aEx '(# *)?NC_FAMILY_READY' "$log" ||
   ! grep -aEx '(# *)?NC_BATCHES [1-9][0-9]* 0' "$log" ||
   ! grep -aEx '(# *)?NC_EXTRAS_READY' "$log"; then
    tail -20 "$log"
    exit 1
fi
python3 scripts/nl_report.py "$dir" --table "$dir/results.tsv"
python3 scripts/nl_aux_report.py "$log" --table "$dir/extras.tsv"
python3 scripts/nl_summary.py "$dir/results.tsv" "$dir/extras.tsv" | tee "$dir/summary.json"
sha256sum build/vm.bin "$dir/results.tsv" "$dir/extras.tsv"
