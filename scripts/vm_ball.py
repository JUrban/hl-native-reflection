#!/usr/bin/env python3
"""Time a disposable shortcut for two straight-line jet functions. No HOL calls."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import resource
import statistics
import subprocess as sp
import sys
import time
from vm_profile import build, sample

# Exactly the shared-field programs used in this experiment.
products = "b07284d969deb20aecc9012fddc6b3e3ad5ea6ed2ae57974300f64a49ee554b4"


def compile_drivers():
    source = Path("src/vm.S").read_text()
    end = ".section .note"
    assert source.count(end) == 1
    for name in ("control", "compare", "fused"):
        asm = build/f"ball-{name}.S"
        code = source
        flags = []
        if name == "control":
            code = code.replace(end, ".global nc_vm_end\nnc_vm_end:\n" + end)
        else:
            flags = ["-DOFFLINE_BALL", "scripts/vm_ball.c"]
            if name == "compare":
                flags.append("-DCROSS_CHECK")
                site, v, raw, rounded = ".Lreturn:", "r13", 37, 132
            else:
                site, v, raw, rounded = ".Ljump:", "r10", 12, 95
            assert code.count(site) == 1
            code = code.replace(site, f"""{site}
    cmp {v},{raw}
    je .Lraw
    cmp {v},{rounded}
    je .Lrounded""")
            code = code.replace(end, Path("scripts/vm_ball.S").read_text() + end)
        asm.write_text(code)
        sp.run(["gcc", "-O3", "-Wall", "-Wextra", "-no-pie", "scripts/vm_probe.c",
                *flags, asm, "-o", build/f"ball-{name}"], check=True)


def test_rejection(prefix):
    # One unit too little radius must disagree in the comparison build.
    damaged = build/"ball-offbyone.c"
    c = Path("scripts/vm_ball.c").read_text()
    assert c.count("(r >> 40) + 2") == 1
    damaged.write_text(c.replace("(r >> 40) + 2", "(r >> 40) + 1"))
    sp.run(["gcc", "-O3", "-Wall", "-Wextra", "-no-pie", "scripts/vm_probe.c",
            "-DOFFLINE_BALL", damaged, "-DCROSS_CHECK", build/"ball-compare.S",
            "-o", build/"ball-wrong"], check=True)
    p = sp.run([build/"ball-wrong", build/f"{prefix}-10171.vm", build/f"{prefix}-10171.bin"])
    if p.returncode != 11:
        raise ValueError(f"off-by-one check returned {p.returncode}")


def digests(paths):
    return [sha256(p.read_bytes()).hexdigest() for p in paths]


events = ["cycles:u", "instructions:u", "branch-misses:u"]


def read_counters(path):
    counts = {}
    for line in path.read_text().splitlines():
        if line.startswith("#") or not line.strip():
            continue
        n, _, label, _, coverage, *_ = line.split(",")
        if label not in events or label in counts:
            raise ValueError(f"unexpected perf event {label}")
        counts[label] = dict(count=int(n), running_pct=float(coverage))
    if list(counts) != events:
        raise ValueError("incomplete perf run")
    return counts


def measure(prefix, i, pairs, counters):
    paths = [build/f"{prefix}-{i}.{e}" for e in ("vm", "bin")]
    hashes = digests(paths)
    prog = paths[0].read_bytes()
    if sha256(prog[12*8:37*8]+prog[95*8:132*8]).hexdigest() != products:
        raise ValueError("unexpected bytecode")
    counts = [int(line.split()[1]) for line in
              (build/f"{prefix}-freq-{i}").read_text().splitlines()]
    assert len(prog) == 8*len(counts)
    a, b = counts[12], counts[95]
    assert set(counts[12:37]) == {a} and set(counts[95:132]) == {b}

    def run(name):
        assert hashes == digests(paths)
        cmd = [build/f"ball-{name}", *paths]
        use_perf = counters and name != "compare"
        if use_perf:
            path = build/f"ball-{name}-{i}.stat"
            cmd = ["perf", "stat", "-o", path, "-x,", "-e", ",".join(events), "--", *cmd]
        start = time.monotonic()
        out = sp.run(cmd, capture_output=True, text=True)
        wall = time.monotonic() - start
        print(i, name, out.returncode, out.stderr.strip(), file=sys.stderr, flush=True)
        out.check_returncode()
        msg = "" if name == "control" else f"products {a} {b}\n"
        m, n = len(counts), paths[1].stat().st_size//8
        match = re.fullmatch(msg + rf"accepted {m} words {n} tokens ([0-9.]+) CPU seconds\n",
                             out.stderr)
        assert not out.stdout and match
        data = dict(cpu_s=float(match[1]),wall_s=round(wall,6))
        if use_perf:
            data["perf"] = read_counters(path)
        return data

    comparison = run("compare")
    times = []
    for j in range(pairs if i != 10171 else 0):
        names = ["control", "fused"]
        row = {name:run(name) for name in (names if j % 2 == 0 else names[::-1])}
        row["ratio"] = row["fused"]["cpu_s"]/row["control"]["cpu_s"]
        times.append(row)
    return dict(record=i, inputs_sha256=hashes, raw=a, rounded=b,
                instructions=25*a+37*b, total=sum(counts), comparison=comparison,
                pairs=times, median_ratio=statistics.median(r["ratio"] for r in times)
                if times else None)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cpu", type=int, default=min(os.sched_getaffinity(0)))
    p.add_argument("--pairs", type=int, default=4)
    p.add_argument("--prefix", choices=["fields","bounded"], default="fields")
    p.add_argument("--counters", action="store_true", help="collect three user-mode perf counters")
    args = p.parse_args()
    if args.pairs <= 0 or args.pairs % 2:
        p.error("choose a positive even pair count")
    limit, high = resource.getrlimit(resource.RLIMIT_STACK)
    if limit != resource.RLIM_INFINITY and limit < 128 << 20:
        resource.setrlimit(resource.RLIMIT_STACK,(128 << 20, high))
    os.sched_setaffinity(0,{args.cpu})
    compile_drivers()
    test_rejection(args.prefix)
    print(json.dumps(dict(cpu=args.cpu, vm_sha256=digests([build/"vm.bin"])[0],
                    gcc=sp.check_output(["gcc","-dumpfullversion"],text=True).strip(),
                    cases=[measure(args.prefix,i,args.pairs,args.counters) for i in sample]), indent=2))
