#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mode=$1
case "$mode" in
    stock) export NC_STOCK=1 NC_FLEET=0 ;;
    native) export NC_STOCK=0 NC_FLEET=1 ;;
    *) exit 2 ;;
esac
export NC_BOOTSTRAP=0
log=build/tame-$mode.log
{
    cat <<'HOL'
needs "x86/proofs/base.ml";;
needs "../../proof/contract.ml";;
needs "../../proof/vm_machine.ml";;
needs "../../proof/vm_template.ml";;
needs "../../proof/tame_tab_program.ml";;
needs "../../proof/tame_zero.ml";;
needs "../../proof/tame_all.ml";;
needs "../../proof/vm_export.ml";;
check_axioms();;
HOL
    cat <<HOL
let nc_export_task file program =
  let m,p,t = program () in
  if hyp t <> [] then failwith "open theorem";
  nc_export_program ("../tame/$mode-" ^ file ^ ".vm") m p;;
nc_export_task "table" nc_table_program;;
nc_export_task "zero" nc_zero_program;;
let m,p,t = nc_zero_program () in
  if hyp NC_VM_MACHINE = [] && hyp t = [] && lhand(concl t) = concl tabprop18
  then (print_term(rand(rand(concl t))); print_newline(); print_endline "NC_TAME_LINK");;
HOL
    if [[ $mode == native ]]; then
        cat <<'HOL'
needs "../../proof/tame_native.ml";;
print_endline ("NC_PIN "^x86_pin());;
set_x86_run true;;
let nc_triangle = time nc_tame_zero ();;
set_x86_run false;;
check_axioms();;
if hyp nc_triangle = [] && length(x86_log()) = 2 then print_endline "NC_TAME_OK";;
HOL
    fi
} | scripts/hol.sh >"$log" 2>&1
if grep -aE '(^|# *)(Error|Exception)(:| in)|Parse error|Unbound (value|module)' "$log" ||
   ! grep -axE '(# *)?NC_TAME_LINK' "$log"; then
    tail -25 "$log"
    exit 1
fi
if [[ $mode == native ]]; then
    grep -axF "# NC_PIN $(cat kernel/bootstrap.sha256)" "$log"
    grep -aE '^(# *)?NC_TAME_CALL' "$log"
    grep -axE '(# *)?NC_TAME_OK' "$log"
fi
sha256sum build/vm.bin build/tame/"$mode"-*.vm
