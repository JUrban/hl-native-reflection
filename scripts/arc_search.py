#!/usr/bin/env python3
"""Regenerate the four arc certificates and their domain checks from a HOL dump."""
from pathlib import Path
import re
import subprocess as sp
import sys

build = Path(__file__).resolve().parents[1] / "build"
expected = {"15865": 1, "15882": 2, "15883": 2, "15884": 2}


def read_dump(path):
    cells, programs, found = {}, {}, {}
    for line in Path(path).read_text(errors="replace").splitlines():
        words = re.sub(r"^# *", "", line).split()
        if words[:1] == ["NLCELL"] and words[1].split("_")[0] in expected:
            assert len(words) == 20
            key = words[1]
            cells[key] = "CELL " + " ".join(words[2:])
            programs[key] = []
        elif words[:1] == ["NLPROG"] and words[1] in cells:
            assert key == words[1]
            instructions = [f"PROG {int(words[3])}"]
            programs[key].append(instructions)
        elif words[:1] == ["NLI"] and cells:
            instructions.append(" ".join(words[1:]))
        elif words[:1] == ["NLARC_DUMP_OK"]:
            found[words[1]] = int(words[-1].split("=")[1])
    assert found == expected
    assert set(cells) == set(expected) | {
        f"{k}_s{i}" for k, n in expected.items() for i in range(n)}
    for key, cell in cells.items():
        fields = [cell, "PROGS " + str(len(programs[key]))]
        for prog in programs[key]:
            assert len(prog) == 1 + int(prog[0].split()[1])
            fields.extend(prog)
        yield key, "\n".join(fields) + "\n"


def main():
    directory = Path(sys.argv[2])
    directory.mkdir(exist_ok=True)
    for key, text in read_dump(sys.argv[1]):
        p = sp.run([build/"nlsearch4", "-r", "best"], input=text, capture_output=True,
                   text=True, timeout=3600, check=True)
        tokens, = [line.split()[1:] for line in p.stdout.splitlines() if line.startswith("TOKENS ")]
        assert tokens
        (directory/f"{key}.tokens").write_text(" ".join(tokens) + "\n")
        print(key, len(tokens), "tokens", flush=True)


if __name__ == "__main__":
    main()
