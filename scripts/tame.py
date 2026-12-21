#!/usr/bin/env python3
"""Materialize the pinned enumeration proofs and adapt their HOL Light names."""
from pathlib import Path
import subprocess as sp

build = Path(__file__).resolve().parents[1] / "build"
out = build / "tame"
out.mkdir(exist_ok=True)
pin = "bce068ce33343cd408a4947df4e43364b41bab0e"


def read(name):
    return sp.check_output(["git", "show", f"{pin}:tame-candle/proof/{name}.ml"],
                           text=True, cwd=build/"fly")


# ITER and RTC are already loaded by the x86 bootstrap.
defs = read("defs")
defs = defs[:defs.index("let ITER =")] + defs[defs.index("let sumn ="):]
(out/"defs.ml").write_text(defs)
for name in "mono1 mono2 mono3 mono4 enc tame2a_gen tame2b_gen layb1 layb2 layb3 layb3b layb4 layb5 layb6 layb7 layb8 layb9 layb10 layb11 layb12 layb13 tame2c_gen tame2d_gen sp_tame4_gen sp_tame5_gen sp_tame6_gen sp_tame7_gen sp_layb14 sp_layb15 sp_layb16 sp_layb17 sp_layb18".split():
    (out/f"{name}.ml").write_text(read(name))
