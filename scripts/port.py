#!/usr/bin/env python3
"""Materialize source fragments under build/. No proof objects are imported."""
from pathlib import Path
import subprocess as sp

root = Path(__file__).resolve().parents[1]
build = root / "build"
out = build / "nl"
out.mkdir(exist_ok=True)


def source(repo, revision, path):
    return sp.check_output(["git", "show", f"{revision}:{path}"],
                           cwd=build/repo, text=True)


candle = source("candle", "1ce3c4022c41517228c66d61cee6a4ee4918d174",
                "candle/compute.ml")
defs = candle[candle.index("let cval_INDUCT"):candle.index("let COMPUTE_INIT_THMS")]
defs = defs[:defs.index(";;", defs.index("let cexp_eq_def"))+2]
assert "Kernel." not in defs
(out / "nc_cval.ml").write_text(defs + "\n")
for name in ["nl0", "nl1", "nl1b"]:
    ml = source("fly", "bce068ce33343cd408a4947df4e43364b41bab0e",
                f"nl-fleet-v4/src/{name}.ml")
    (out / f"{name}.ml").write_text(ml)
