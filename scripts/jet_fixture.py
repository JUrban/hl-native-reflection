#!/usr/bin/env python3
"""Numerical smoke test. Use the original expression dump for record 10171."""
from fractions import Fraction
from math import ceil, floor
from pathlib import Path
import csv
import hashlib

build = Path(__file__).resolve().parents[1] / "build"
with (build / "corpus.tsv").open() as f:
    row, = [r for r in csv.DictReader(f, delimiter="\t") if r["record"] == "10171"]
source = row["source"]
assert source == "prep-8631418063" and row["index"] == "0"
data = (build / row["certificate"]).read_bytes()
assert hashlib.sha256(data).hexdigest() == row["sha256"]
assert data.split() == [b"0"]
dump = (build / "fly/nl-fleet-v4/data/dump0.txt").read_text()
start = dump.index("NLSRC_BEGIN 336 " + source + "\n")
lines = dump[start:dump.index("NLSRC_END 336\n", start)].splitlines()
assert lines[1] == "NLSRC_CASES 336 1"
assert lines[3] == "NLPROG s336_0 f0 26"
assert lines[-2:] == ["NLPROG_END s336_0 f0", "NLREC_END s336_0"]


def ball(a, b):
    lo = floor(Fraction(a) * (1 << 40))
    hi = ceil(Fraction(b) * (1 << 40))
    assert lo <= hi
    mid = (lo + hi) // 2
    return ((max(mid, 0), max(-mid, 0)), max(hi-mid, mid-lo))


def encode_list(xs):
    acc = 0
    for x in reversed(xs):
        acc = x, acc
    return acc


def literal(x):
    if isinstance(x, int):
        return f"(Cexp_num {x})"
    a, b = x
    return f"(Cexp_pair {literal(a)} {literal(b)})"


p = lines[2].split()
assert p[:2] == ["NLDOM", "s336_0"] and p[8] == "|" and len(p) == 15
boxes = [ball(a, b) for a, b in zip(p[2:8], p[9:])]
cell = boxes[-1]
for v in reversed(boxes[:-1]):
    cell = v, cell
prog = []
for line in lines[4:-2]:
    head, op, *args = line.split()
    assert head == "NLI"
    if op == "V":
        arg = int(args[0])
    elif op == "C":
        arg = ball(*args)
    else:
        refs = [len(prog)-1-int(i) for i in args]
        assert all(0 <= j < len(prog) for j in refs)
        arg = refs[0] if op == "N" else tuple(refs)
    prog.append(("CVASMN".index(op), arg))
assert len(prog) == 26
stack = literal((cell, 0))
programs = literal((encode_list(prog), 0))
expr = f"nl_cert4 (tokens:cval) {stack} {programs}"
(build / "nl/nc_sample.ml").write_text(f"let nc_sample = `{expr}`;;\n")
# y consists of (value << 1) + tag, last token first.
(build / "sample.tokens").write_bytes(b"".join(
    (abs(t)*2 + int(t < 0)).to_bytes(8, "little")
    for t in reversed(list(map(int, data.split())))))
