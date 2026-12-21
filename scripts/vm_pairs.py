#!/usr/bin/env python3
"""Alternate two HOL-generated programs on identical tokens and VM bytes."""
import argparse
from hashlib import sha256
import json
import os
import re
import resource
import statistics
import subprocess as sp
import sys
import time
from vm_profile import build, compile_probe


def measure(cpu, i, pairs, variant, baseline):
    names = [baseline,variant]
    key = variant + "_over_" + baseline
    files = {k:[build/f"{k}-{i}.{ext}" for ext in ["vm","bin"]] for k in names}
    digests = {k:[sha256(p.read_bytes()).hexdigest() for p in paths] for k,paths in files.items()}
    assert digests[baseline][1] == digests[variant][1]
    result = []
    for j in range(pairs):
        row = {}
        for name in (names if j % 2 == 0 else names[::-1]):
            paths = files[name]
            assert digests[name] == [sha256(p.read_bytes()).hexdigest() for p in paths]
            start = time.monotonic()
            out = sp.run([build/"probe", *paths], capture_output=True, check=True, text=True)
            wall = time.monotonic() - start
            match = re.fullmatch(r"accepted (\d+) words (\d+) tokens ([0-9.]+) CPU seconds\n",out.stderr)
            assert match and not out.stdout
            row[name] = dict(words=int(match[1]),tokens=int(match[2]),
                             cpu_s=float(match[3]),wall_s=round(wall,6))
            print(i, j, name, out.stderr.strip(), file=sys.stderr, flush=True)
        row[key] = row[variant]["cpu_s"]/row[baseline]["cpu_s"]
        result.append(row)
    return dict(cpu=cpu, record=i, inputs_sha256=digests, pairs=result,
                median_ratio=statistics.median(r[key] for r in result))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cpu", type=int, default=min(os.sched_getaffinity(0)))
    parser.add_argument("--pairs", type=int, default=4)
    parser.add_argument("--variant", choices=["direct","fields"], default="direct")
    parser.add_argument("--baseline", choices=["profile","direct"], default="profile")
    args = parser.parse_args()
    if args.baseline == args.variant:
        parser.error("choose two different programs")
    if args.pairs <= 0 or args.pairs % 2:
        parser.error("choose a positive even pair count")
    limit, high = resource.getrlimit(resource.RLIMIT_STACK)
    if limit != resource.RLIM_INFINITY and limit < 128 << 20:
        resource.setrlimit(resource.RLIMIT_STACK,(128 << 20, high))
    os.sched_setaffinity(0,{args.cpu})
    compile_probe()
    result = dict(vm_sha256=sha256((build/"vm.bin").read_bytes()).hexdigest(),
                  cases=[measure(args.cpu,i,args.pairs,args.variant,args.baseline) for i in [13067,16608]])
    print(json.dumps(result, indent=2))
