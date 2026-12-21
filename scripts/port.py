#!/usr/bin/env python3
"""Materialize source fragments under build/. No proof objects are imported."""
from pathlib import Path
import re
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

# Prepare the reference development separately from the definitions-only
# test. The latter lets us work on bytecode before replaying real analysis.

fleet = "bce068ce33343cd408a4947df4e43364b41bab0e"


def nl(name):
    return source("fly", fleet, f"nl-fleet-v4/src/{name}.ml")


def section(name, start, end):
    text = nl(name)
    return text[text.index(start):text.index(end)]


def fragments(name, names):
    text = nl(name)
    found = []
    for key in names.split():
        m = re.search(r"^let (?:rec )?" + key + r"\b.*?;;", text, re.S | re.M)
        if not m:
            raise ValueError(f"{name}: {key}")
        found.append(m.group())
    return "\n\n".join(found)


modules = ("nl2 nl3 nl3b nl3c nl3d nl3e nl4t nl4 nl4b nl5a nl5b nl5c nl5d "
           "nl5e nl5f nl5g nl5h nl5i nl5j nl5k nl6 nl7 nl8 v2a v2b v2c v2d "
           "v3a v3b v3c v4a v4c v4d").split()
for name in modules:
    (out / f"{name}.ml").write_text(nl(name))
(out / "nl_eqs.ml").write_text(section("nl_eqs", "let NL_RUN_COMPUTE", "let nl_cv_prog"))
(out / "v2g.ml").write_text(section("v2g", "let NL_FAST_TAC", "let nl_code_defs3"))
(out / "v2h.ml").write_text(section("v2h", "let NL_NTH_SUC", "let nl_swap_eq"))
(out / "v4f_eqs.ml").write_text(section("v4f", "let NL_RUN4_COMPUTE", "let nl_cert_eqs4_cache"))

# Only these constructors and code equations are needed to experiment with
# the translator. Use the complete source files above for soundness proofs.
selected = {
    "nl2": "cell_path",
    "nl3": "fst snd snds tup_get mk_tup range six tv tgk thij thsym bT bV bGk",
    "nl3d": "up cell_w rsum wdot wdotn widen jcomplete",
    "nl3e": "num",
    "nl4": "app2 pairs zero_ball one_ball mk_t idx tbin tadd tsub tneg gmul hmul tmul",
    "nl4b": "tconst tvar_defs",
    "nl5a": "bdouble", "nl5b": "binvpos", "nl5c": "brecip",
    "nl5d": "isqrt_step isqrt_loop fuel_term isqrt bsqrt",
    "nl5f": "hcomp tcomp", "nl5g": "bpos va dv", "nl5h": "bhalf",
    "nl5j": "invk_ball atn_poly_ball atn_poly batn",
    "nl7": "nth bnegtest", "nl_eqs": "cv_num",
    "nl8": "eleft eright cell_set left right",
    "v2a": "tscale xc xk tmulv_defs",
    "v2b": "kconst kvar_defs kvar kadd ksub kneg kscale kmul kmulv_defs kmulv kunary",
    "v3a": "r65_ball bmat",
    "v3b": "ratk_ball mat_poly_ball dmat_poly_ball mat_poly dmat_poly bsmall bmat0 bmatx bgtm1 tmatop kmat",
    "v4a": "bsqraw bsq tinvop2 tsqrtop2 tatnop2 kinv2 ksqrt2 katn2",
    "v4c": "step4 run4 ketok3 cellok4",
    "v4d": "cert4",
}
defs = [fragments(name, " ".join("nl_" + k for k in keys.split()))
        for name, keys in selected.items()]
defs += [fragments("nl6", "NL_IF_EQ_NUM"), fragments("nl5d", "NL_ISQRT_LOOP_COMPUTE"),
         fragments("v4d", "NL_CERT_COMPUTE_V4")]
(out / "nc_jet_defs.ml").write_text("\n\n".join(defs) + "\n")

# Record reconstruction, including the HOL proofs generated from the real
# functions, interval enclosures, vector domain and complete target.
compat = source("fly", fleet, "nl-fleet-v4/plans/compat.ml")
(out / "nc_compat.ml").write_text(compat.replace("Term.compare", "compare"))
(out / "nc_hminus.ml").write_text(source("fly", fleet,
    "tools/nl_stock_projection_hminus_setup.ml"))
for name in "nlsrc nlreify nlrec1 nlrec2 nlrec3 nlrec4 v3e".split():
    code = nl(name)
    if name == "nlrec3":
        code = (code[:code.index("let nl_cert_eqs_cache")] +
                section(name, "let nl_cv_tokens", "let nl_pass_thm") +
                code[code.index("let nl_final_thm"):])
    code = re.sub(r"fun p -> ((?:Nl|I3)_(?:add|sub|mul)) p\b",
                  r"fun (x,y) -> \1 (x,y)", code)
    (out / f"{name}.ml").write_text(code)

# Retain a possible certificate premise through normalization. Discharge
# only the interval membership introduced by specialization.
norm = section("nlnorm", "let nl_norm_fallbacks", "let nl_final_thm")
# V4 pads all inputs to real^6. New HOL uses type numerals for dimensions.
norm = norm.replace("(M_taylor.get_dim o fst o dest_forall o concl) th0", "6")
norm = norm.replace("DISCH_ALL o Misc_functions.MY_PROVE_HYP",
                    "DISCH (lhand (concl (SPEC v1 (REWRITE_RULE[SUBSET] domain_sub_th)))) "
                    "o Misc_functions.MY_PROVE_HYP")
pads = section("v3g", "let nl_pad_var", "let nl_job_dump")
pads = pads.replace("hyp final <> []", "hyp final <> hyp pass")
(out / "nc_normalize.ml").write_text(norm + "\n" + pads)

# Source verifier for the 51 records without a V4 certificate. Restore the
# general dimension lookup in its version of the normalization code.
legacy = section("nllegacy", "module Nl_legacy_params", "let nl_job_legacy")
legacy += section("nlnorm", "let nl_norm_fallbacks", "let nl_final_thm")
legacy += section("nllegacy2", "let nl_legacy_finish", "let nl_legacy_report")
(out / "nc_legacy.ml").write_text(legacy)

for name in ("nlsharp1", "nlsharp3"):
    (out / f"{name}.ml").write_text(nl(name))
mono = section("nlsharp2", "let nl_record_term", "let nl_sharp_eqs_cache")
mono += nl("nlsharp2")[nl("nlsharp2").index("let nl_grad_thm"):]
mono = mono.replace("compute (nl_sharp_eqs ()) call", "nc_gradient call")
mono = mono.replace("let _,progs = nl_get_progs3 fs", "let progs = nl_make_progs3 (map (nl_get_pkg3 10) fs)")
(out / "nc_mono.ml").write_text(mono.replace("!nl_pp", "10"))
sharp = section("nlsharp4", "let nl_ineqm_parts", "let nl_sharp_targets")
sharp += section("nlsharp4", "let nl_sharp_point_thm", "let nl_sharp_mono")
sharp += section("nlsharp4", "let nl_sharp_unfold", "let nl_sharp_finish")
(out / "nc_sharp.ml").write_text(sharp)
arc = section("nlarc", "let NL_ASN_SIDE", "let nl_arc_prove")
arc = arc.replace("!nl_pp", "10").replace("nl_pass_thm5", "nc_pass")
arc = arc.replace("let nl_arc_dump label index =", "let nl_arc_dump src label index =")
arc = arc.replace("    let src = snd (hd !nl_cur_source) in\n", "")
(out / "nc_arc.ml").write_text(arc)
(out / "nc_closed.ml").write_text(section("nlspec", "let nl_record0", "(* dump entry"))
