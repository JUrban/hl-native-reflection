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

# The multivariate library and s2n both define "eventually". Keep the
# bootstrap intact and install a notation for limits once the net type
# exists. The logical name of the limit predicate is nc_net_eventually.
mv = out / "Multivariate"
mv.mkdir(exist_ok=True)
metric = source("hol-light", "18bf208633d206f69a63d7691630ed5ade0626fb",
                "Multivariate/metric.ml")
pieces = ["let eventually = new_definition", "let cauchy_in = new_definition",
          "let CONTRACTIBLE_SPACE_RETRACTION_MAP_IMAGE = prove",
          "let METRIZABLE_SPACE_COMPLETION = prove"]
cuts = [0] + [metric.index(k) for k in pieces] + [len(metric)]
for j, (a, b) in enumerate(zip(cuts, cuts[1:])):
    part = metric[a:b]
    if j == 1:
        part = ('override_interface ("eventually",\n'
                '  mk_var("nc_net_eventually",`:(A->bool)->(A)net->bool`));;\n' + part)
    (out / f"nc_metric{j}.ml").write_text(part)
(mv / "metric.ml").write_text("".join(
    f'needs "nc_metric{j}.ml";;\n' for j in range(len(cuts)-1)))
