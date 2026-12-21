#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
workers=$1
group=$2
case "$group" in small|v4) ;; *) exit 2 ;; esac
[[ $workers =~ ^[1-9][0-9]*$ ]]
log=build/join-$group.log
n=$(python3 scripts/nl_join.py "$group")
NC_FLEET=1 NC_STOCK=0 NC_BOOTSTRAP=0 scripts/hol.sh >"$log" 2>&1 <<HOL
needs "x86/proofs/base.ml";;
needs "../../proof/contract.ml";;
print_endline ("NC_PIN "^x86_pin());;
needs "../../proof/vm_native.ml";;
needs "../../proof/vm_template.ml";;
needs "../../proof/vm_divrem.ml";;
needs "../../proof/nl_v4.ml";;
needs "../../proof/nl_prefix.ml";;
#directory "+threads";;
#load "threads.cma";;
needs "../../proof/nl_join.ml";;
let get_result =
  if x86_log() <> [] then failwith "prior observations";
  let t = nc_join_nl $workers 8 "../join-$group.tsv" $n in fun () -> t;;
HOL
if grep -aE '(^|# *)(Error|Exception)(:| in)|Parse error|Unbound (value|module)' "$log" ||
   ! grep -axF "# NC_PIN $(cat kernel/bootstrap.sha256)" "$log" ||
   ! grep -aE "^(# *)?NC_JOIN_OK $n " "$log"; then
    tail -25 "$log"
    exit 1
fi
python3 scripts/nl_join_report.py "$group" "$log" >build/join-$group.json
sha256sum build/vm.bin build/join-"$group".{tsv,json}
