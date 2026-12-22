#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
workers=$1
group=$2
case "$group" in
    small|v4) ordinary=$group ;;
    mixed) ordinary=small ;;
    all) ordinary=v4 ;;
    *) exit 2 ;;
esac
case "${3:-standard}" in
    standard) driver=nl_join; join=nc_join_nl; name=$group ;;
    series) driver=nl_series_join; join=nc_join_series; name=series-$group ;;
    *) exit 2 ;;
esac
extra=''
finish='fun t -> t'
if [[ $ordinary != "$group" ]]; then
    python3 scripts/nl_extra.py
    extra='needs "../../proof/nl_combine.ml";;'
    finish=nc_join_remaining
fi
[[ $workers =~ ^[1-9][0-9]*$ ]]
conclusion=''
case "${4:-cases}" in
    cases) ;;
    reassemble|kepler)
        [[ $group == all ]]
        python3 scripts/nl_reassemble.py
        name=$name-reassembled
        conclusion='needs "../../proof/nl_conclusion.ml";;
let NC_THE_NONLINEAR_INEQUALITIES = time nc_reassemble (get_result ());;' ;;
    *) exit 2 ;;
esac
if [[ ${4:-} == kepler ]]; then
    name=kepler
    export NC_GRAPH_WORKERS=$workers OCAMLRUNPARAM=l=256M
    conclusion+=$'\nneeds "../../proof/kepler.ml";;'
fi
log=build/join-$name.log
n=$(python3 scripts/nl_join.py "$ordinary")
NC_FLEET=1 NC_STOCK=0 NC_BOOTSTRAP=0 scripts/hol.sh >"$log" 2>&1 <<HOL
use_file_raise_failure := true;;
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
needs "../../proof/$driver.ml";;
$extra
needs "../../proof/nl_inventory.ml";;
needs "../../proof/nl_close.ml";;
let get_result =
  if x86_log() <> [] then failwith "prior observations";
  let ordinary = $join $workers 8 "../join-$ordinary.tsv" $n in
  let t = nc_close_joined (($finish) ordinary) in fun () -> t;;
time nc_print_joined (SPEC_ALL (get_result ()));;
$conclusion
HOL
if grep -aE '(^|# *)(Error|Exception)(:| in)|Parse error|Unbound (value|module)' "$log" ||
   ! grep -axF "# NC_PIN $(cat kernel/bootstrap.sha256)" "$log" ||
   ! grep -aE "^(# *)?NC_QUANTIFIED [0-9]+ [0-9]+" "$log" ||
   ! grep -aE "^(# *)?NC_JOIN_OK $n " "$log"; then
    tail -25 "$log"
    exit 1
fi
if [[ -n $conclusion ]]; then
    grep -aE '^(# *)?NC_REJECTED_WRONG_LEAF$' "$log"
    grep -aE '^(# *)?NC_NONLINEAR_OK 23242 812 541 3 [0-9]+$' "$log"
fi
if [[ $join == nc_join_series ]]; then
    grep -aE '^(# *)?NC_BOX_COUNTS ' "$log"
fi
if [[ $ordinary != "$group" ]]; then
    grep -aE '^(# *)?NC_COMBINE_OK 60 22 ' "$log"
    python3 scripts/nl_aux_report.py "$log" --table "build/join-$name-extras.tsv"
fi
python3 scripts/nl_join_report.py "$ordinary" "$log" >"build/join-$name.json"
python3 scripts/nl_inventory.py "$group" "$log" | tee "build/join-$name-inventory.json"
sha256sum build/vm.bin "build/join-$ordinary.tsv" "build/join-$name.json"
if [[ $name == kepler ]]; then
    grep -axF 'NC_KEPLER_OK 3 5735 15990' "$log"
    grep -axF 'NC_FINAL_OK 3 21725' "$log"
    python3 scripts/kepler_lp.py "$log" >build/kepler/lp.json
    python3 scripts/kepler_audit.py --full build/kepler/full.audit | tee build/kepler/audit.json
    python3 scripts/kepler_session.py build/kepler/events.log.gz --from-log "$log" >build/kepler/session.json
fi
