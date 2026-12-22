#!/usr/bin/env python3
"""Port proof scripts after nonlinear/merge_ineq.hl. Preserve the statements."""
from pathlib import Path
import subprocess as sp

build = Path(__file__).resolve().parents[1] / "build"
src = build / "flyspeck"
pin = "1ce0353008eba83d3c76ae9a25c3c242e4802d53"
out = build / "kepler"
out.mkdir(exist_ok=True)
ports = []


def read(name):
    return sp.check_output(
        ["git", "show", f"{pin}:text_formalization/{name}"], cwd=src
    ).decode("latin-1").replace("\r\n", "\n")


def write(name, text):
    ports.append(name)
    p = out / name
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_bytes(text.encode("latin-1"))


# The old proof selects assumptions by position after WF_INDUCT_TAC.
# Prove the same result directly by induction on the finite set W.
name = "local/WRGCVDR.hl"
s = read(name)
i = s.index("let EXISTS_SMALLEST_ELMS = prove_by_refinement")
a = s.index("[WF_INDUCT_TAC", i)
b = s.index(";;", a)
s = s[:i] + s[i:a].replace("prove_by_refinement", "prove") + r"""
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`W:A->bool`,`W:A->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`x:A`;`s:A->bool`] THEN
  REWRITE_TAC[NOT_INSERT_EMPTY; IN_INSERT] THEN
  STRIP_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `s:A->bool = {}` THENL
   [EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN ASM_MESON_TAC[];
    FIRST_X_ASSUM (MP_TAC o MATCH_MP (TAUT `(a ==> b ==> c ==> d) ==> a /\ b /\ c ==> d`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC) THEN
    ASM_CASES_TAC `(ll:A->A->bool) x v` THENL
     [EXISTS_TAC `x:A`; EXISTS_TAC `v:A`] THEN ASM_MESON_TAC[]])""" + s[b:]
write(name, s)

(out / "ports.ml").write_text(
    "let nc_fly_ports = [" + ";".join(f'"{f}"' for f in ports) + "];;\n"
)
