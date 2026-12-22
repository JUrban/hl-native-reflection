#!/usr/bin/env python3
"""Summarize checked VM inputs, preserving multiplicity across parallel runs."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import struct

root = Path(__file__).resolve().parents[1]
vm = "6ef55d95de808b0a06aa85b2cac9489f961252ca20aca2be922bb9943d7fbe09"


def read_exact(f, n):
    b = f.read(n)
    if len(b) != n:
        raise ValueError("truncated observation")
    return b


def summarize(f):
    def group(n, graph):
        hashes = []
        programs = tokens = 0
        for _ in range(n):
            sizes = read_exact(f, 8)
            m, k = struct.unpack(">II", sizes)
            if (not 0 < m <= 8 << 20 or k > 8 << 20 or m % 8 or k % 8 or
                    (graph and k)):
                raise ValueError("invalid input lengths")
            programs += m
            tokens += k
            hashes.append(sha256(sizes + read_exact(f, m + k)).digest())
        return dict(observations=n, program_bytes=programs, token_bytes=tokens,
                    distinct=len(set(hashes)),
                    sorted_sha256=sha256(b"".join(sorted(hashes))).hexdigest())

    if read_exact(f, 4) != b"NCA1":
        raise ValueError("unknown audit format")
    nl, tg = struct.unpack(">II", read_exact(f, 8))
    result = dict(vm_sha256=vm, nonlinear=group(nl, False), graphs=group(tg, True))
    if f.read(1):
        raise ValueError("trailing bytes")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("audit", type=Path)
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    if sha256((root / "build/vm.bin").read_bytes()).hexdigest() != vm:
        raise ValueError("unexpected interpreter")
    with args.audit.open("rb") as stream:
        result = summarize(stream)
    if args.full and (result["nonlinear"]["observations"] != 5735 or
                      result["graphs"]["observations"] != 15990):
        raise ValueError("unexpected joint observation counts")
    print(json.dumps(result, indent=2))
