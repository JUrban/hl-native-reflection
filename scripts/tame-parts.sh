#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
p=$1
workers=$2
[[ $workers =~ ^[1-9][0-9]*$ ]]
case "$p" in
    [0123]) cases=("$p"); hol="[$p]" ;;
    all) cases=(0 1 2 3); hol='[0;1;2;3]'; scripts/tame-archive.sh ;;
    *) exit 2 ;;
esac
log=build/tame/parts-$p.log
case "$p" in
    [01]) logic=cases; methods=nc_tg_small ;;
    *) logic=large; methods=nc_tg_large ;;
esac
python3 scripts/tame_tree.py "${cases[@]}"
for q in "${cases[@]}"; do
    if ((q == 0)); then
        python3 scripts/tame_plan.py 0 --nodes 150000
    else
        python3 scripts/tame_plan.py "$q"
    fi
    sha256sum build/tame/p"$q".{tree,parts,archive}
done
if [[ ${3:-} == prepare ]]; then exit 0; fi
NC_FLEET=1 NC_STOCK=0 NC_BOOTSTRAP=0 scripts/hol.sh >"$log" 2>&1 <<HOL
needs "x86/proofs/base.ml";;
needs "../../proof/contract.ml";;
print_endline ("NC_PIN "^x86_pin());;
needs "../../proof/vm_native.ml";;
needs "../../proof/vm_template.ml";;
needs "../../proof/tame_native.ml";;
#directory "+threads";;
#load "threads.cma";;
needs "../../proof/tame_$logic.ml";;
let classification = nc_tg_replay_with $methods $workers $hol;;
HOL
if grep -aE '(^|# *)(Error|Exception)(:| in)|Parse error|Unbound (value|module)|NC_PART_FAILED' "$log" ||
   ! grep -axF "# NC_PIN $(cat kernel/bootstrap.sha256)" "$log" ||
   ! grep -aE "^(# *)?NC_GRAPH_REPLAY ${#cases[@]} [1-9][0-9]*$" "$log"; then
    tail -25 "$log"
    exit 1
fi
grep -aE "^(# *)?NC_(TAME_CALL|PARTS_OK|GRAPH_REPLAY)" "$log"
sha256sum build/vm.bin
python3 scripts/tame_results.py "$p" "$workers" >"build/tame/parts-$p.json"
