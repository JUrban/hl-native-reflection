#!/usr/bin/env python3
"""Isolate the two archive constructors to compare their actual HOL terms."""
from pathlib import Path
import subprocess as sp

root = Path(__file__).resolve().parents[1]
build = root / "build"
pin = "1ce0353008eba83d3c76ae9a25c3c242e4802d53"
good = sp.check_output(["git", "show",
    f"{pin}:text_formalization/tame/good_list_archive.hl"],
    cwd=build / "flyspeck", text=True)
encoder = (root / "proof/tame_encode.ml").read_text()
archive = (root / "proof/tame_archive.ml").read_text()
original = (root / "proof/tame_original.ml").read_text()
# Avoid printing either literal in the toplevel.
(build / "tame/lp_terms.ml").write_text(
    "module Nc_archive_terms = struct\n" +
    good[good.index("let archive_const_name"):good.index("(* A custom list printer")] +
    good[good.index("let create_num_list"):good.index("let archive_const =")] +
    encoder[encoder.index("let nc_job_cons"):encoder.index("let nc_job_hints")] +
    archive[archive.index("let nc_tg_archive"):archive.index("let NC_ARCHIVE_ALL")] +
    original[original.index("let nc_flyspeck_archive"):original.index("let NC_ARCH_APP_ZERO")] +
    "end;;\n")
