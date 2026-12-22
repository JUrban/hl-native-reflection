#!/usr/bin/env python3
"""Short, standalone regression for the graph interface, outside the full build."""
from pathlib import Path
import subprocess as sp

build = Path(__file__).resolve().parents[1] / "build"
src = build / "flyspeck"
pin = "1ce0353008eba83d3c76ae9a25c3c242e4802d53"


def extract(name, start, end=";;"):
    s = sp.check_output(["git", "show", f"{pin}:{name}"], cwd=src, text=True)
    a = s.index(start)
    b = s.index(end, a) + (2 if end == ";;" else 0)
    # The full project runs an extra syntactic check before new_definition.
    return s[a:b].replace("new_definition'", "new_definition") + "\n"


def text(name, *markers):
    return extract("text_formalization/" + name + ".hl", *markers)


parts = [
    """
needs "Library/rstc.ml";;
hide_constant "phi";;
parse_as_infix("::",(12,"right"));;
override_interface ("::", `CONS`);;
parse_as_infix("POWER",(24,"right"));;
module Hypermap = struct
""",
    text("hypermap/hypermap", "let POWER = new_recursive_definition"),
    "end;;\nmodule Ssrfun = struct\n",
    *(extract("formal_ineqs/lib/ssrfun.hl", f"let {k} = ")
      for k in ("oapp", "obind", "omap")),
    "end;;\nmodule Seq = struct\n",
    *(extract("jHOLLight/Examples/seq-compiled.hl", f"let {k} = ")
      for k in ("cat", "map", "foldr", "sumn", "flatten")),
    """
let map_MAP = prove(`map = MAP`,REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
                    LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[map;MAP]);;
end;;
module Tame_defs = struct
""",
    text("tame/tame_defs", "let the = new_definition", "end;;"),
    "end;;\nmodule Tame_defs2 = struct\n",
    text("tame/tame_defs2", "let C_EL = new_definition", "let planegraph ="),
    "end;;\nmodule Import_tame_classification = struct\n",
    "let parse_as_infix' = parse_as_infix;;\n",
    text("tame/import_tame_classification", 'make_overloadable "vertices"', "end;;"),
    "end;;\n",
]
(build / "kepler/graph-setup.ml").write_text("".join(parts))
