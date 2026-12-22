#!/bin/bash
# New extended process. Require an empty observation history throughout.
set -euo pipefail
cd "$(dirname "$0")/.."
stop=$1
check=''
prepare=''
case "$stop" in
    hypermap) file=hypermap/hypermap.hl ;;
    before-lp) file=../formal_lp/hypermap/verify_all.hl ;;
    reduction)
        file=../formal_lp/hypermap/verify_all.hl
        python3 scripts/tame.py
        for p in 0 1 2 3; do
            python3 scripts/tame_plan.py "$p" --archive-only
        done
        check='needs "../../proof/kepler_reduction.ml";;
               let () =
                 if x86_log() <> [] || axioms() <> nc_initial_axioms
                 then failwith "reduction audit";
                 check_axioms();
                 print_thm NC_KEPLER_REDUCTION; print_newline();
                 print_endline "NC_FLY_RESULT_OK";;' ;;
    lp-trial)
        file=../formal_lp/hypermap/verify_all.hl
        check='needs "../../proof/kepler_lp_trial.ml";;
               let () =
                 nc_lp_trial 20 "hard_2.dat";
                 nc_lp_trial 20 "hard_10.dat";
                 if x86_log() <> [] || axioms() <> nc_initial_axioms
                 then failwith "LP trial audit";
                 print_endline "NC_FLY_RESULT_OK";;' ;;
    lp|lp-baseline)
        file=tame/linear_programming_results.hl
        if [[ $stop == lp-baseline ]]; then
            prepare='nc_kepler_through "../formal_lp/hypermap/verify_all.hl";;
                     needs "../../proof/kepler_lp.ml";;
                     nc_lp_cache 0;;
                     Flyspeck_lp.nc_balanced := false;;
                     print_endline "NC_LP_BASELINE";;'
        fi
        check='nc_check_fly_result Linear_programming_results.linear_programming_results_th
                  (mk_const("linear_programming_results",[]));;' ;;
    implication)
        file=general/the_kepler_conjecture.hl
        check='nc_check_fly_result The_kepler_conjecture.tame_nonlinear_imp_kepler_conjecture
                  (mk_imp(mk_conj(mk_const("import_tame_classification",[]),
                                  mk_const("the_nonlinear_inequalities",[])),
                          mk_const("the_kepler_conjecture",[])));;' ;;
    *) echo 'Use STOP=hypermap, before-lp, reduction, lp-trial, lp-baseline, lp or implication.' >&2; exit 2 ;;
esac
if [[ $stop != hypermap ]]; then scripts/tame-archive.sh; fi
export NC_KEPLER_STOP=$file
log=build/kepler-$stop.log
OCAMLRUNPARAM=l=256M NC_FLEET=1 NC_STOCK=0 NC_BOOTSTRAP=0 scripts/hol.sh >"$log" 2>&1 <<HOL
use_file_raise_failure := true;;
needs "x86/proofs/base.ml";;
needs "../../proof/contract.ml";;
set_x86_run false;;
print_endline ("NC_PIN "^x86_pin());;
let nc_initial_axioms = axioms();;
needs "../../proof/kepler_compat.ml";;
$prepare
let () =
  if x86_log() <> [] || axioms() <> nc_initial_axioms then failwith "bootstrap";
  nc_kepler_through (Sys.getenv "NC_KEPLER_STOP");;
let nc_check_fly_result th goal =
  if hyp th <> [] || concl th <> goal then failwith "unexpected Flyspeck theorem";
  print_thm th; print_newline(); print_endline "NC_FLY_RESULT_OK";;
$check
HOL
if grep -aE '(^|# *)(Error|Exception)(:| in)|Parse error|Unbound (value|module)|corrupted neutral state' "$log" ||
   ! grep -axF "# NC_PIN $(cat kernel/bootstrap.sha256)" "$log" ||
   ! grep -axF "NC_FLY_THROUGH $file 3 0" "$log"; then
    tail -30 "$log"
    exit 1
fi
if [[ -n $check ]]; then
    grep -axF NC_FLY_RESULT_OK "$log"
fi
if [[ $stop == lp-baseline ]]; then
    python3 scripts/kepler_lp.py --baseline "$log" >build/kepler/lp-baseline.json
fi
