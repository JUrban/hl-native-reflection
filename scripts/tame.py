#!/usr/bin/env python3
"""Materialize the pinned enumeration proofs and adapt their HOL Light names."""
from pathlib import Path
import re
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
# The full Flyspeck session already has the rotation and isomorphism
# definitions. Keep all the proofs starting at the first rotation lemma.
iso = read("layb5")
(out/"fly_layb5.ml").write_text(iso[iso.index("(* ---- rotations ---- *)"):])
# The LP library already has Ssrfun.omap. Derive the two equations
# requested by the subdivision proof instead of defining it again.
options = read("layb8")
i = options.index("let omap = new_recursive_definition option_RECURSION")
j = options.index(";;", i)
eqs = options[options.index("`", i):j]
(out/"fly_layb8.ml").write_text(options[:i] + "let omap = prove\n (" + eqs +
    ",\n  REWRITE_TAC[Ssrfun.omap;Ssrfun.obind;Ssrfun.oapp])" + options[j:])
for name in "mono1 mono2 mono3 mono4 enc tame2a_gen tame2b_gen layb1 layb2 layb3 layb3b layb4 layb5 layb6 layb7 layb8 layb9 layb10 layb11 layb12 layb13 tame2c_gen tame2d_gen sp_tame4_gen sp_tame5_gen sp_tame6_gen sp_tame7_gen sp_layb14 sp_layb15 sp_layb16 sp_layb17 sp_layb18".split():
    code = read(name)
    if name in ("layb11", "layb12", "layb13") or name.startswith("sp_layb"):
        # Until the native table call, these proofs carry one explicit premise.
        code = re.sub(r"\bprove\b", "nc_table_prove", code)
    (out/f"{name}.ml").write_text(code)

for name in "tame2a tame2b tame2c tame2d sp_tame4 sp_tame5 sp_tame6 sp_tame7".split():
    (out/f"{name}.sx").write_bytes(sp.check_output(
        ["git", "show", f"{pin}:tame-candle/src/{name}.sx"], cwd=build/"fly"))
(out/"walk7.sx").write_bytes((build.parent/"src/walk7.sx").read_bytes())
sp.run(["python3", build/"fly/tame-candle/src/gen2.py", out/"walk7.sx",
        out/"walk7.ml", "NC_WALK7"], check=True)

(out/"hints0.ml").write_text(read("hints0"))
final = sp.check_output(["git", "show", f"{pin}:tame-candle/runs/rebuild/final2.ml"],
                        text=True, cwd=build/"fly")
(out/"seed.ml").write_text(final[final.index("let tg_suc_thm"):final.index("let tg_state_inj")])

(out/"parts7.sx").write_bytes((build.parent/"src/parts7.sx").read_bytes())
sp.run(["python3", build/"fly/tame-candle/src/gen2.py", out/"parts7.sx",
        out/"parts7.ml", "NC_PARTS7"], check=True)
(out/"rn7_arch.ml").write_text(read("rn7_arch"))

(out/"forest7.sx").write_bytes((build.parent/"src/forest7.sx").read_bytes())
sp.run(["python3", build/"fly/tame-candle/src/gen2.py", out/"forest7.sx",
        out/"forest7.ml", "NC_FOREST7"], check=True)
