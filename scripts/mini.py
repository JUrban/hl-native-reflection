#!/usr/bin/env python3
"""Measure equivalent nc_max theorems with one external monotonic clock."""
import argparse
import csv
import os
from pathlib import Path
import re
from statistics import median
import subprocess as sp
import time

root = Path(__file__).resolve().parents[1]
os.chdir(root)
args = argparse.ArgumentParser(description=__doc__)
args.add_argument("--cpu", type=int, default=min(os.sched_getaffinity(0)))
args.add_argument("--stock", action="store_true")
args.add_argument("--scale", action="store_true", help="compare engines at 262,144 boxes")
opt = args.parse_args()
if opt.scale and opt.stock:
    args.error("the larger comparison uses only Candle and native code")
suffix = "-scale" if opt.scale else ""
os.sched_setaffinity(0, {opt.cpu})
env = dict(os.environ, NC_STOCK=str(int(opt.stock)), NC_BOOTSTRAP="0",
           CML_HEAP_SIZE="4096", CML_STACK_SIZE="256")
rows = []
err = re.compile(r"^(?:# *)?(?:Error[: ]|Exception:|EXCEPTION:|Parse error|Unbound (value|module))")
expected = "NC_MINI_DONE"


def run(name, cmd, sources, route):
    path = Path(f"build/mini-{name}{suffix}.log")
    print("Starting", name, "on CPU", opt.cpu, "log", path, flush=True)
    p = sp.Popen([cmd], env=env, stdin=sp.PIPE, stdout=sp.PIPE, stderr=sp.STDOUT)
    start = None
    local = []
    matches = done = 0
    errors = []
    with path.open("wb") as log:
        p.stdin.write((sources + '\nprint_endline "NC_MINI_DONE";;\n').encode())
        p.stdin.close()
        for raw in p.stdout:
            now = time.perf_counter_ns()
            log.write(raw)
            line = raw.decode(errors="replace").strip().removeprefix("# ").lstrip()
            if err.match(line):
                errors.append(line)
            if line.startswith("NC_BEGIN "):
                assert start is None
                start = now, line.split()[1]
            elif line.startswith("NC_END "):
                assert start and start[1] == line.split()[1]
                seconds = (now - start[0]) / 1e9
                trial = int(start[1])
                local.append((opt.cpu, route, trial, seconds))
                print(route, trial, seconds, flush=True)
                start = None
            elif line in ("NC_CANDLE_MATCH", "NC_HOL_MATCH"):
                matches += 1
            elif line == expected:
                done += 1
    code = p.wait()
    if (code or errors or start or done != 1 or matches != 5
            or [r[2] for r in local] != list(range(1, 6))):
        raise SystemExit(f"bad {name} session ({code}, {matches} matches): {errors[:3]}, see {path}")
    rows.extend(local)
    print(route, "median", median(r[3] for r in local), flush=True)


hol = '''
needs "x86/proofs/base.ml";;
needs "../../proof/contract.ml";;
needs "../../proof/mini_machine.ml";;
needs "../../proof/mini_derived.ml";;
check_axioms();;
'''
if opt.stock:
    route = "derived"
    hol += 'let evaluate = nc_eval_max;;\n'
else:
    route = "native"
    hol += '''
needs "../../proof/mini_native.ml";;
if x86_runs() <> [] then failwith "unexpected native proof";;
set_x86_run true;;
nc_mini_check ();;
let evaluate = nc_native_max;;
'''
grid = 262144 if opt.scale else 8192
# The largest product of the two odd midpoints is k^2 - 1 for even k.
expected_eq = f"`nc_max {grid} {grid} = {grid * grid + 2 * grid}`"
hol += f'''
let mini_trial i =
  print_endline ("NC_BEGIN " ^ string_of_int i);
  let result = evaluate {grid} in
  print_endline ("NC_END " ^ string_of_int i);
  if hyp result <> [] || concl result <> {expected_eq} then
    failwith "bad maximum";
'''
if not opt.scale:
    hol += '''
  let th = nc_finish_max result in
  if hyp th <> [] || not (aconv (concl th)
    `!x. &0 <= x /\\ x <= &1 ==> x * (&1-x) < &2501 / &10000`)
  then failwith "incorrect conclusion";
  print_thm th; print_newline();
'''
hol += '''
  print_endline "NC_HOL_MATCH";;
do_list mini_trial [1;2;3;4;5];;
check_axioms();;
'''
if not opt.stock:
    hol += 'set_x86_run false;;\n'
run(route, "scripts/hol.sh", hol, route)
if not opt.stock:
    candle = f'''
#use "hol.ml";;
loads "candle/compute.ml";;
loads "{root / 'candle/mini.ml'}";;
nc_candle_grid {grid} {expected_eq};;
'''
    run("candle", "build/candle/candle.sh", candle, "candle")
with open(f"build/mini-{route}{suffix}.csv", "w") as f:
    out = csv.writer(f, lineterminator="\n")
    out.writerow(["cpu", "route", "trial", "seconds"])
    out.writerows(rows)
