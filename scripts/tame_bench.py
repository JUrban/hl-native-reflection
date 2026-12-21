#!/usr/bin/env python3
"""Alternate the two unverified p=0 enumerators. Compare every output file."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import statistics
import subprocess as sp
import time

pin = "bce068ce33343cd408a4947df4e43364b41bab0e"
build = Path(__file__).resolve().parents[1] / "build"
work = build / "tame"
names = ["tame_enum", "sp_enum7"]


def run(name):
    path = work / (name + ".txt")
    path.unlink(missing_ok=True)
    t = time.perf_counter()
    res = sp.run([work/name, "0", path], capture_output=True, text=True, check=True)
    elapsed = time.perf_counter() - t
    raw = path.read_bytes()
    assert len(raw.splitlines()) == 501
    assert "p=0 visited=312763 final_visits=501 " in res.stdout
    if name == "sp_enum7":
        assert " x_step6=322945" in res.stdout
        assert "FAILURES certificate=0 bound_mismatch=0 model=0 final_face_size=0" in res.stdout
        assert not re.search(r"(?:mismatch|duplicate_insert)=[1-9]", res.stdout)
    return dict(name=name, seconds=round(elapsed, 6), output_sha256=hashlib.sha256(raw).hexdigest(),
                counters=res.stdout.strip().splitlines()[-6:])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cpu", type=int, default=min(os.sched_getaffinity(0)))
    args = parser.parse_args()
    work.mkdir(exist_ok=True)
    os.sched_setaffinity(0, {args.cpu})
    result = dict(pin=pin, p=0, cpu=args.cpu, flags=["-O3"],
                  compiler=sp.check_output(["gcc", "--version"], text=True).splitlines()[0])
    for name in names:
        source = sp.check_output(["git", "show", f"{pin}:tame-candle/ref/{name}.c"],
                                 cwd=build/"fly")
        (work/(name+".c")).write_bytes(source)
        sp.run(["gcc", *result["flags"], name+".c", "-o", name], cwd=work, check=True)
    observations = []
    counters = {}
    for pair in range(6):
        for name in names[::(-1)**pair]:
            row = run(name)
            lines = row.pop("counters")
            assert counters.setdefault(name, lines) == lines
            observations.append(dict(pair=pair+1, **row))
    assert len({r["output_sha256"] for r in observations}) == 1
    result.update(observations=observations, counters=counters, median_seconds={
        name: statistics.median(r["seconds"] for r in observations if r["name"] == name)
        for name in names})
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
