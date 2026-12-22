#!/usr/bin/env python3
"""Extract the pinned Flyspeck proofs, omitting all serialization code."""
from pathlib import Path
import subprocess as sp

build = Path(__file__).resolve().parents[1] / "build"
pin = "1ce0353008eba83d3c76ae9a25c3c242e4802d53"


def source(name):
    return sp.check_output(["git", "show", f"{pin}:text_formalization/{name}"],
                           cwd=build / "flyspeck", text=True)


def part(s, start, end):
    i = s.index(start)
    return s[i:s.index(end, i)]


def emit(name, body):
    assert "Serialization." not in body
    (build / "nl" / name).write_text(body)


mk = source("nonlinear/mk_all_ineq.hl")
tame = source("tame/ssreflect/tame_lemmas-compiled.hl")
pack = source("packing/YSSKQOY.hl")
main = source("general/the_main_statement.hl")
terminal = source("local/terminal.hl")


# Three declarations are repeated in the full development. Check the
# generating expressions against the copies in the downstream files.
def same(left, right):
    if left.strip() != right.strip():
        raise ValueError("the two Flyspeck declarations differ")


same(part(mk, "let lp_ineqs_def =", "let nonlinear_imp"),
     part(main, "let lp_ineqs_def =", "let good_linear_programming_results"))
same(part(mk, "let the_nonlinear_inequalities =", "let mk_nonlinear()"),
     part(main, "let the_nonlinear_inequalities =", "let tame_classification ="))
same(part(mk[mk.index("let main_nonlinear ="):], "let is_main = function", "    th;;"),
     part(terminal, "let is_main = function", "  let th1 = "))
# Only the two declaration blocks are needed here. Keep their OCaml
# module names local. The HOL constants have Flyspeck's original names.
emit("nc_groups.ml",
     "module Nc_groups = struct\nopen Optimize;;\nopen Hales_tactic;;\n"
     "module Tame_lemmas = struct\n" +
     part(tame, "let deprecated_quads", "let reflection =") +
     part(tame, "let kcblrqc_ineq_tml", "open Tame_general") +
     "end;;\nmodule Ysskqoy = struct\n" +
     part(pack, "let pack_ineq_tml", "(* ===") +
     "end;;\n" +
     part(mk, "let rec get_const_names", "let the_nonlinear_inequalities =") +
     part(mk, "let mk_nonlinear()", "let nonlinear_imp_the_nonlinear_inequalities") +
     part(main, "let the_nonlinear_inequalities =", "let tame_classification =") +
     "end;;\n")
emit("nc_group_imp.ml",
     "module Nc_group_imp = struct\nopen Optimize;;\nopen Hales_tactic;;\nopen Nc_groups;;\n" +
     part(mk, "let nonlinear_imp_the_nonlinear_inequalities", "let prep_ineqs =") +
     "end;;\n")
# Fail on the first missed proof. Flyspeck's diagnostic variant also
# prints the failure but returns TRUTH, which would fail later at UNDISCH.
merge = part(mk, "let prep_ineqs =", "(* (* tests for quads:")
merge = merge.replace("(report m';(m',TRUTH))", "failwith m'")
assert "TRUTH" not in merge
emit("nc_unsplit.ml",
     "module Nc_unsplit = struct\nopen Optimize;;\nopen Hales_tactic;;\nopen Nc_groups;;\n" +
     merge + "end;;\n")
emit("nc_prepared.ml",
     "let nc_prepared stored =\n  let open Hales_tactic in\n"
     "  let prep_ineqs = !Prep.prep_ineqs in\n"
     "  let prep_nonlinear_thml = map (fun t -> t.idv,Hashtbl.find stored t.idv) prep_ineqs in\n" +
     part(mk, "let prep_thms =", "let the_nonlinear_inequalities = prove_by_refinement")
     .replace(";;", " in") + "  prepared_nonlinear;;\n")
