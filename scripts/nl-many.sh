#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
case "${1:-many}" in
    many) log=build/nl-many.log; driver=nl_many_test; test=nc_many_test; marker=NC_MANY_OK
          extra='needs "../../proof/nl_shared_test.ml";;
nc_compare_loaders ();;' ;;
    series) log=build/nl-series.log; driver=nl_series_test; test=nc_test_series
            marker=NC_SERIES_OK; extra='' ;;
    *) exit 2 ;;
esac
python3 scripts/nl_many.py
NC_FLEET=1 NC_STOCK=0 NC_BOOTSTRAP=0 scripts/hol.sh >"$log" 2>&1 <<HOL
needs "x86/proofs/base.ml";;
needs "../../proof/contract.ml";;
print_endline ("NC_PIN "^x86_pin());;
needs "../../proof/vm_native.ml";;
needs "../../proof/vm_template.ml";;
needs "../../proof/vm_divrem.ml";;
needs "../../proof/nl_v4.ml";;
needs "../../proof/nl_prefix.ml";;
needs "../../proof/$driver.ml";;
let get_result = let th = $test () in fun () -> th;;
$extra
HOL
if grep -aE '(^|# *)(Error|Exception)(:| in)|Parse error|Unbound (value|module)' "$log" ||
   ! grep -axF "# NC_PIN $(cat kernel/bootstrap.sha256)" "$log" ||
   ! grep -aEx "(# *)?$marker" "$log"; then
    tail -25 "$log"
    exit 1
fi
if [[ $marker == NC_SERIES_OK ]]; then
    grep -aE '^(# *)?NC_SERIES' "$log"
    exit 0
fi
grep -aEx '(# *)?NC_LOADERS_OK' "$log"
grep -aE '^(# *)?NC_(MANY|LOADERS)' "$log"
python3 scripts/nl_many_report.py "$log" >build/nl-many.json
grep -aE '^NC_LOADERS ' "$log" >build/nl-loaders.txt
sha256sum build/vm.bin build/nl-many.json
