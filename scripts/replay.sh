#!/bin/bash
# Non-interactive replays must reject toplevel errors as well as a bad exit.
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:-stock}
log=build/$mode.log
case $mode in
    stock) export NC_STOCK=1 ;;
    bootstrap) python3 scripts/overlay.py --bootstrap ;;
    native) make overlay ;;
    *) exit 2 ;;
esac
pin=$(cat kernel/bootstrap.sha256)
{
    printf '%s\n' 'needs "x86/proofs/base.ml";;' 'needs "../../proof/contract.ml";;'
    if [[ $mode != stock ]]; then
        printf '%s\n' 'print_endline ("NC_PIN "^x86_pin());;'
    fi
    if [[ $mode != bootstrap ]]; then
        printf '%s\n' 'needs "../../proof/observe.ml";;' 'needs "../../proof/arithmetic.ml";;'
        printf '%s\n' 'if exists (fun th -> hyp th <> [] || not (freesin [] (concl th))) [NC_OBSERVE;NC_ADD;NC_MUL] then failwith "open theorem";;'
    fi
    if [[ $mode == native ]]; then
        printf '%s\n' 'needs "../../proof/conversions.ml";;' \
          'if x86_runs() <> [] then failwith "unexpected native proof";;' \
          'set_x86_run true;;' \
          'let nc_check tm conv refconv = if not (equals_thm (conv tm) (refconv tm)) then failwith "disagreement";;' \
          'nc_check `18446744073709551615 + 1` NATIVE_ADD_CONV NUM_ADD_CONV;;' \
          'nc_check `18446744073709551615 * 18446744073709551617` NATIVE_MULT_CONV NUM_MULT_CONV;;' \
          'set_x86_run false;;' \
          'if length(x86_runs()) <> 2 then failwith "wrong audit";;'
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
