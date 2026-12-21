#!/usr/bin/env python3
"""Build a shadow HOL directory without modifying the upstream source."""
import argparse
import hashlib
import json
import re
from pathlib import Path

args = argparse.ArgumentParser(description=__doc__)
modes = args.add_mutually_exclusive_group()
modes.add_argument("--fleet", action="store_true", help="use the long-running monitor")
modes.add_argument("--bootstrap", action="store_true", help="omit the rule entirely")
opt = args.parse_args()

root = Path(__file__).resolve().parents[1]
src = root / "build/hol-light"
dst = root / ("build/bootstrap-hol" if opt.bootstrap else "build/native-hol")
kernel = root / "kernel"
if opt.fleet:
    dst = root / "build/fleet-hol"
dst.mkdir(exist_ok=True)
for path in src.iterdir():
    if path.name in (".git", "fusion.ml", "hol.ml"):
        continue
    target = dst / path.name
    if not target.is_symlink():
        target.symlink_to(path)


def splice(s, anchor, text):
    if s.count(anchor) != 1:
        raise ValueError(f"unexpected upstream text at {anchor}")
    return s.replace(anchor, text)


(dst / "hol.ml").write_text('#load "unix.cma";;\nlet nc_process_ok = function Unix.WEXITED 0 -> true | _ -> false;;\n' + (src / "hol.ml").read_text())
s = (src / "fusion.ml").read_text()
a = "      val new_basic_type_definition :"
s = splice(s, a, "      val x86_pin : unit -> string\n" + a)
a = "  let new_basic_definition tm ="
s = splice(s, a, (kernel / "pin.ml.inc").read_text() + "\n" + a)
a = "the_definitions := dth::(!the_definitions); dth"
s = splice(s, a, """the_definitions := dth::(!the_definitions);
             if cname = "nc_computes" then nc_freeze();
             dth""")
a = '    let a = Var("a",aty) and r = Var("r",rty) in'
s = splice(s, a, a + """
    nc_type_defs := (tyname,absname,repname,P)::(!nc_type_defs);""")
if not opt.bootstrap:
    expected = (kernel / "bootstrap.sha256").read_text().strip()
    if not re.fullmatch("[0-9a-f]{64}", expected):
        raise SystemExit("invalid pin")
    monitor = root / ("build/monitor-fleet" if opt.fleet else "build/monitor")
    digest = hashlib.sha256(monitor.read_bytes()).hexdigest()
    a = "      val x86_pin : unit -> string"
    s = splice(s, a, a + """
      val set_x86_run : bool -> unit
      val x86_log : unit -> (thm * string * string * string)list
      val x86_runs : unit -> (thm * term * term * term)list
      val X86_RUN : thm -> term -> term -> thm""")
    config = f"""
  let nc_expected = "{expected}"
  let nc_monitor = {json.dumps(str(monitor), ensure_ascii=False)}
  let nc_monitor_hash = "{digest}"
"""
    a = "end;;\n\ninclude Hol;;"
    s = splice(s, a, config + (kernel / "run.ml.inc").read_text() + "\n" + a)
(dst / "fusion.ml").write_text(s)
