#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
p=$1
workers=$2
[[ $p =~ ^[0123]$ && $workers =~ ^[1-9][0-9]*$ ]]
log=build/tame/parts-$p.log
base=build/tame/p$p
python3 scripts/tame_tree.py "$p"
if ((p == 0)); then
    python3 scripts/tame_plan.py 0 --nodes 150000
else
    python3 scripts/tame_plan.py "$p"
fi
sha256sum "$base".{tree,parts,archive}
NC_FLEET=1 NC_STOCK=0 NC_BOOTSTRAP=0 scripts/hol.sh >"$log" 2>&1 <<HOL
needs "x86/proofs/base.ml";;
needs "../../proof/contract.ml";;
print_endline ("NC_PIN "^x86_pin());;
needs "../../proof/vm_native.ml";;
needs "../../proof/vm_template.ml";;
needs "../../proof/tame_native.ml";;
#directory "+threads";;
#load "threads.cma";;
needs "../../proof/tame_workers.ml";;
needs "../../proof/tame_archive.ml";;
let p = $p;;
let archive =
  if p = 0 then tri_archive else
  nc_tg_archive (el p ["";"quad_archive";"pent_archive";"hex_archive"])
    "../tame/p$p.archive";;
let enlarge = nc_tg_inclusions archive;;
let jobs = nc_tg_jobs "../tame/p$p.parts";;
let results = Array.make (length jobs) (None:thm option);;
check_axioms();;
set_x86_run true;;
let table = let _,_,th = nc_table_program () in MP th (nc_tame_observe "table" nc_table_program);;
let started = Unix.gettimeofday ();;
nc_tg_process $workers table results (nc_tg_pending jobs results);;
set_x86_run false;;
let proved = nc_tg_results results;;
let join = nc_tg_rejoin p (lhand(concl archive)) enlarge;;
let classification = join jobs proved;;
let negative js ts =
  try ignore (join js ts); false with Failure _ -> true;;
let guards =
  if p = 0 then negative jobs (rev proved) && negative (tl jobs) (tl proved) else true;;
let target = rand(concl(SPECL [nc_ix p;lhand(concl archive)] NC_CLASSIFY)) in
if guards && hyp classification = [] && aconv (concl classification) target
   && length (x86_log()) = 1 + length jobs then
  (check_axioms();
   Printf.printf "NC_PARTS_OK %d %d %.6f\n%!" p (length jobs) (Unix.gettimeofday () -. started));;
HOL
if grep -aE '(^|# *)(Error|Exception)(:| in)|Parse error|Unbound (value|module)|NC_PART_FAILED' "$log" ||
   ! grep -axF "# NC_PIN $(cat kernel/bootstrap.sha256)" "$log" ||
   ! grep -aE "^(# *)?NC_PARTS_OK $p [1-9][0-9]* " "$log"; then
    tail -25 "$log"
    exit 1
fi
sha256sum build/vm.bin
python3 scripts/tame_results.py "$p" "$workers" >"build/tame/parts-$p.json"
