#!/bin/bash
# Non-interactive replays must reject toplevel errors as well as a bad exit.
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:-stock}
log=build/$mode.log
export NC_BOOTSTRAP=0 NC_STOCK=0
case $mode in
    stock) export NC_STOCK=1 ;;
    bootstrap) export NC_BOOTSTRAP=1; python3 scripts/overlay.py --bootstrap ;;
    native|bench|altered) make overlay ;;
    *) exit 2 ;;
esac
pin=$(cat kernel/bootstrap.sha256)
if [[ $mode == altered ]]; then
    printf '%s\n' 'loadt "../../scripts/test_altered.ml";;' 'check_axioms();;' |
        scripts/hol.sh >"$log" 2>&1
    ! grep -aE '(^|# *)(Error|Exception)(:| in)|Parse error|Unbound (value|module)' "$log" || exit 1
    grep -aEx '(# *)?NC_ALTERED_REJECTED' "$log"
    exit
fi
{
    printf '%s\n' 'needs "x86/proofs/base.ml";;' 'needs "../../proof/contract.ml";;'
    if [[ $mode != stock ]]; then
        printf '%s\n' 'print_endline ("NC_PIN "^x86_pin());;'
    fi
    if [[ $mode != bootstrap ]]; then
        printf '%s\n' 'needs "../../proof/a1.ml";;' 'nc_a1_check();;'
    fi
    if [[ $mode == stock ]]; then
        printf '%s\n' 'loadt "../../scripts/images.ml";;'
    elif [[ $mode == bench ]]; then
        printf '%s\n' 'needs "../../proof/conversions.ml";;' \
          '#directory "..";;' '#load "ncbench.cmo";;' \
          'loadt "../../scripts/bench.ml";;' 'set_x86_run true;;' \
          'print_endline "NC_BENCH_START";;' 'nc_bench_all ();;' \
          'set_x86_run false;;' 'print_endline "NC_BENCH_FINISH";;'
    elif [[ $mode == native ]]; then
        printf '%s\n' 'needs "../../proof/test_run.ml";;' \
          'if x86_runs() <> [] then failwith "unexpected native proof";;' \
          'nc_test_run();;'
    fi
    printf '%s\n' 'check_axioms(); print_endline "NC_REPLAY_OK";;'
} | scripts/hol.sh >"$log" 2>&1
if grep -aE '(^|# *)(Error|Exception)(:| in)|Parse error|Unbound (value|module)' "$log" ||
   ! grep -aEx '(# *)?NC_REPLAY_OK' "$log"; then
    tail -25 "$log"
    exit 1
fi
if [[ $mode != stock ]]; then
    grep -aE '^(# *)?NC_PIN ' "$log"
    grep -aqEx "(# *)?NC_PIN $pin" "$log" || { echo "bootstrap mismatch" >&2; exit 1; }
fi
if [[ $mode == native ]]; then
    grep -aEx '(# *)?NC_RUN_OK' "$log"
fi
if [[ $mode == stock ]]; then
    cmp build/a1-images.txt results/a1-images.txt
elif [[ $mode == bench ]]; then
    python3 scripts/bench_table.py "$log" build/a1.csv
fi
