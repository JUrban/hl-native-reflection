#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
workers=$1
[[ $workers =~ ^[1-9][0-9]*$ ]]
log=build/tame/path-test.log
python3 scripts/tame_tree.py 0
python3 scripts/tame_plan.py 0 --nodes 150000
NC_FLEET=1 NC_STOCK=0 NC_BOOTSTRAP=0 scripts/hol.sh >"$log" 2>&1 <<HOL
needs "x86/proofs/base.ml";;
needs "../../proof/contract.ml";;
print_endline ("NC_PIN "^x86_pin());;
needs "../../proof/vm_native.ml";;
needs "../../proof/vm_template.ml";;
needs "../../proof/tame_native.ml";;
#directory "+threads";;
#load "threads.cma";;
needs "../../proof/tame_path_test.ml";;
let classification = nc_path_replay $workers;;
HOL
if grep -aE '(^|# *)(Error|Exception)(:| in)|Parse error|Unbound (value|module)|NC_PART_FAILED' "$log" ||
   ! grep -axF "# NC_PIN $(cat kernel/bootstrap.sha256)" "$log" ||
   ! grep -aEx '(# *)?NC_PATH_TEST_OK' "$log" ||
   ! grep -aEx '(# *)?NC_PATH_REPLAY 14' "$log"; then
    tail -25 "$log"
    exit 1
fi
tail -15 "$log"
sha256sum build/vm.bin
