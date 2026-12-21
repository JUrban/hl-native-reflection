#!/usr/bin/env python3
"""Port the pinned Flyspeck verifier in a build directory."""
from pathlib import Path
import re
import subprocess as sp

build = Path(__file__).resolve().parents[1] / "build"
src = build / "flyspeck"
assert sp.check_output(["git", "rev-parse", "HEAD"], cwd=src, text=True).strip() == \
    "1ce0353008eba83d3c76ae9a25c3c242e4802d53"
sp.run(["git", "diff", "--quiet", "HEAD"], cwd=src, check=True)
for path in sp.check_output(["git", "ls-files", "formal_ineqs"], cwd=src, text=True).splitlines():
    p = Path(path).relative_to("formal_ineqs")
    if p.suffix != ".hl":
        continue
    ml = (src / path).read_bytes().decode("latin-1")
    if p.parts[0] in ("informal", "trig"):
        ml = re.sub(r"\bInt (?=[(\w])", "Num.num_of_int ", ml)
    if str(p) == "taylor/m_taylor.hl":
        # Type numerals are recursive tybit0/tybit1 applications here.
        old = "int_of_string o fst o dest_type o hd o tl"
        assert ml.count(old) == 3
        ml = ml.replace(old, "Num.int_of_num o dest_finty o hd o tl")
    if str(p) == "trig/series.hl":
        # The second summability assumption introduces a second witness l'.
        # Only the original summability witness is needed for REAL_SUMS_OFFSET.
        ml = ml.replace("FIRST_ASSUM (MP_TAC o SPEC `k + 1` o MATCH_MP REAL_SUMMABLE_FROM_ELSEWHERE) THEN", "")
    if str(p) == "trig/sin_cos.hl":
        ml = ml.replace("; ODD_DOUBLE]", "; ODD_DOUBLE; ODD; NOT_ODD; EVEN_DOUBLE]")
    dest = build / "formal" / p
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_bytes(ml.encode("latin-1"))

# Use the prover's own definitions and tactics. The optional verbose
# wrappers in Flyspeck require an older OCaml quotation interface.
strict = (src / "text_formalization/build/strictbuild.hl").read_text()
strict = strict.replace('loadt (flyspeckpath "general/debug.hl");;', '')
strict = strict[:strict.index("(* verbose error reporting *)")]
(build / "nl").mkdir(exist_ok=True)
(build / "nl/nc_strict.ml").write_text(strict)

# ASM_SIMP_TAC now closes the premises of WF_FINITE in the first
# application. The two theorem statements stay exactly as upstream.
trig = (src / "text_formalization/trigonometry/trig2.hl").read_text()
trig = trig.replace(" ASM_SIMP_TAC[FINITE_RESTRICT] THEN\n"
                    " ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN\n"
                    " REWRITE_TAC[WF]", " ASM_SIMP_TAC[FINITE_RESTRICT] THEN\n REWRITE_TAC[WF]")
trig = trig.replace("ANTS_TAC THENL [ASM_MESON_TAC[]; REWRITE_TAC[WF]] THEN",
                    "TRY (ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC]) THEN REWRITE_TAC[WF] THEN")
(build / "nl/nc_trig2.ml").write_text(trig)

# Use the original case enumeration, stopping before the external
# serialization interface. No deserialized theorem is required.
cases = (src / "text_formalization/nonlinear/break_case_exec.hl").read_text()
cases = cases[:cases.index("let prove_serialize_processed_idq")] + "end;;\n"
(build / "nl/nc_break.ml").write_text(cases)
