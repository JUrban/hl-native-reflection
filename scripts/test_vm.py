#!/usr/bin/env python3
"""Exercise the prototype in a monitor child. No HOL inference is made here."""
from pathlib import Path
import random
import struct
import subprocess as sp
import sys
import time

build = Path(__file__).resolve().parents[1] / "build"
code = (build / "vm.bin").read_bytes()


def execute(program, data=b"", expect=True):
    assert len(program) % 8 == len(data) % 8 == 0
    req = struct.pack("<4s6I", b"NCR1", len(code), len(program)//8,
                      len(data)//8, 0, 1 << 26, 1) + code + program + data
    p = sp.run([build/"monitor"], input=req, capture_output=True, timeout=16)
    if expect:
        assert p.returncode == 0 and p.stdout == req, (p.returncode, p.stderr, program[:32])
    else:
        assert p.returncode == 1 and not p.stdout and b"error status" in p.stderr, p.stderr


def op(code, a=0, b=0, drop=0, imm=0):
    return struct.pack("<BBBBI", code, a, b, drop, imm)


def lit(n):
    if n < 1 << 32:
        return op(4, imm=n)
    return (lit(n >> 31) + lit(1 << 31) + op(14, 0, 1, 2)
            + lit(n & ((1 << 31)-1)) + op(12, 0, 1, 2))


def controls():
    halt = op(0)
    execute(lit(1) + halt)
    for prog in (b"", halt, lit(0) + halt, lit(1) + op(5, 2) + halt,
                 op(20), op(1, imm=7), lit(1) + op(5, 0, 0, 2) + halt):
        execute(prog, expect=False)
    execute(op(9) + halt, struct.pack("<Q", 0))
    execute(op(7) + op(8) + lit(7) + op(10, 0, 1, 2) + halt, struct.pack("<Q", 15))
    execute(lit(1) + lit(0) + op(6, 0, 1, 2) + op(8, 0, 0, 1) + halt)
    execute(lit(2) + op(3, 0, 0) + halt, expect=False)
    execute(lit(1) + lit(3) + op(3, 1, 0, 1) + halt)
    execute(lit(0) + op(2, 0, 0, 1, 3) + halt + lit(1) + halt)
    execute(lit(1) + op(2, 0, 0, 0, 3) + halt)
    # The last 16 bytes below the value stack cannot fit another node.
    # Run 4095 batches of 384 allocations, then fill to the exact limit.
    batch = op(6) + op(6, drop=1)*383
    body = lit(1) + lit(4095) + batch + op(13, 1, 2, 2)
    loop = body + op(2, imm=len(body)//8+2) + op(1, imm=2)
    for extra in (382, 383):
        execute(loop + op(6) + op(6, drop=1)*(extra-1) + lit(1) + halt,
                expect=(extra == 382))
    rng = random.Random(10171)
    pairs = [(0, 0), (1, 0), (2**64-1, 2**64-1), (10**12, 2**40)]
    pairs.extend((rng.randrange(2**64), rng.randrange(2**64)) for _ in range(12))
    count = 0
    for a, b in pairs:
        for i, n in enumerate((int(a == b), int(a < b), a+b, max(0, a-b),
                               a*b, a//b if b else 0, a % b if b else a), 10):
            # For wide products test by dividing the result back down,
            # since assembling a wide expected literal also uses MUL.
            if i == 14 and b:
                expr = lit(b) + lit(a) + op(i, 0, 1, 1) + op(15, 0, 1, 2)
                n = a
            else:
                expr = lit(b) + lit(a) + op(i, 0, 1, 2)
            execute(expr + lit(n) + op(10, 0, 1, 2) + halt)
            count += 1
    print(count, "arithmetic controls passed, plus control flow, pairs and rejections")


def sample(name="sample.vm"):
    p = (build / name).read_bytes()
    y = (build / "sample.tokens").read_bytes()
    start = time.monotonic()
    execute(p, y)
    print("Record 10171 numerical test accepted in", time.monotonic()-start, "s")
    for bad in [b"", y+y, struct.pack("<Q", 2), struct.pack("<Q", 3)]:
        execute(p, bad, expect=False)
    print("Rejected empty stream, trailing leaf, wrong disjunct and incomplete split")


if __name__ == "__main__":
    if "--source" in sys.argv:
        sample("source.vm")
    elif "--sample" in sys.argv:
        sample()
    else:
        controls()
