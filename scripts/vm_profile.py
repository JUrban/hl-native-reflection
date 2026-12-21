#!/usr/bin/env python3
"""Profile trusted, locally exported inputs outside HOL and the monitor."""
from collections import Counter
import argparse
import csv
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import resource
import subprocess as sp
from nl_jobs import build, example, family

sample = [10171, 13067, 16608]
opnames = "halt jump cond return literal copy pair fst snd ispair equal less add sub mul div mod".split()
stages = "source bytecode contract tokens apply join".split()


def compile_probe():
    src = Path("src/vm.S").read_text()
    assert src.count(".section .note") == src.count("    inc r13") == 1
    src = src.replace(".section .note", ".global nc_vm_end\nnc_vm_end:\n.section .note")
    for mode in ("probe", "count"):
        path = build/f"{mode}.S"
        code = src
        if mode == "count":
            code = code.replace("    inc r13", "    inc QWORD PTR [freq+r13*8]\n    inc r13")
        path.write_text(code)
        flags = ["-DCOUNT"] if mode == "count" else []
        sp.run(["gcc", "-Wall", "-O2", "-Wa,-L", "-no-pie", *flags,
                "scripts/vm_probe.c", path, "-o", build/mode], check=True)


def profile(prefix, cpu, perf):
    limit, high = resource.getrlimit(resource.RLIMIT_STACK)
    if limit != resource.RLIM_INFINITY and limit < 128 << 20:
        resource.setrlimit(resource.RLIMIT_STACK, (128 << 20, high))
    os.sched_setaffinity(0, {cpu})
    compile_probe()
    for i in sample:
        paths = [build/f"{prefix}-{i}.{ext}" for ext in ["vm", "bin"]]
        with (build/f"{prefix}-freq-{i}").open("w") as out:
            sp.run([build/"count", *paths], check=True, stdout=out)
    if perf:
        data = build/f"{prefix}-cycles.data"
        sp.run(["perf", "record", "-o", data, "-e", "cycles:u", "-c", "1000003",
                "--", build/"probe", *paths], check=True)
        with (build/f"{prefix}-cycles.txt").open("w") as out:
            sp.run(["perf", "script", "-i", data, "-F", "ip"], check=True, stdout=out)


def cycles(prefix):
    lines = sp.check_output(["nm", "-an", build/"probe"], text=True).splitlines()
    labels = [(int(w[0],16),w[2]) for line in lines if len(w:=line.split()) == 3
              and w[2].startswith((".L", "nc_vm"))]
    start, end = (next(addr for addr,k in labels if k == name)
                  for name in ["nc_vm", "nc_vm_end"])
    assert end - start == 987
    with (build/f"{prefix}-cycles.txt").open() as f:
        ips = Counter(int(l.strip(),16) for l in f if l.strip())
    bins = Counter()
    for a,n in ips.items():
        key = max(pair for pair in labels if pair[0] <= a)[1] if start <= a < end else "outside"
        bins[key] += n
    return dict(period=1000003, event="cycles:u", record=16608,
                samples=sum(bins.values()), labels=dict(bins))


def count(prefix, i):
    raw = (build/f"{prefix}-{i}.vm").read_bytes()
    with (build/f"{prefix}.map").open() as f:
        names = {int(k):v for k,v in (line.split() for line in f)}
    assert names[1] == "nl_and" and names[max(names)] == "literals"
    blocks, ops = Counter(), Counter()
    curr = "startup"
    with (build/f"{prefix}-freq-{i}").open() as f:
        for j,line in enumerate(f):
            pc,n = map(int,line.split())
            assert j == pc and n >= 0
            curr = names.get(pc,curr)
            blocks[curr] += n
            ops[opnames[raw[pc*8]]] += n
    assert (j+1)*8 == len(raw) and ops["halt"] == 1
    return dict(per_function=dict(blocks), per_opcode=dict(ops), executed=sum(ops.values()))


def report(prefix, log, perf):
    with (build/"corpus.tsv").open() as f:
        corpus = list(csv.DictReader(f, delimiter="\t"))
    rows = {}
    ok = 0
    for line in log.read_text(errors="replace").splitlines():
        line = re.sub("^# *", "", line)
        if line.startswith("NC_PRICE "):
            _,i,stage,*times = line.split()
            r = rows.setdefault(int(i), dict(stages={}))
            assert len(times) == 3 and stage not in r["stages"]
            r["stages"][stage] = dict(zip(("wall","self","children"),map(float,times)))
        elif line.startswith("NC_PRICED "):
            _,rid,m,n = line.split()
            i = int(rid)
            r = rows[i]
            assert list(r["stages"]) == stages and "words" not in r
            r.update(words=int(m),tokens=int(n),leaves=int(corpus[i]["leaves"]))
            assert r["tokens"] == 2*r["leaves"] - 1
            for ext,size in (("vm",int(m)),("bin",int(n))):
                raw = (build/f"{prefix}-{i}.{ext}").read_bytes()
                assert len(raw) == 8*size
                r[f"{ext}_sha256"] = sha256(raw).hexdigest()
            if i in sample:
                r.update(count(prefix,i))
        elif line.startswith("NC_PACK "):
            _,idx,ext,trial,secs = line.split()
            r = rows[(example + family + [16608])[int(idx)]]
            t = r.setdefault("packing_s",{}).setdefault(ext,[])
            assert int(trial) == len(t)+1 and float(secs) >= 0
            t.append(float(secs))
        elif line == "NC_PROFILE_OK":
            ok += 1
    assert ok == 1 and list(rows) == example + family + [16608]
    assert all("words" in row for row in rows.values())
    assert all(len(rows[i]["packing_s"][ext]) == 5 for i in sample for ext in (".vm",".bin"))
    result = dict(interpreter=sha256((build/"vm.bin").read_bytes()).hexdigest(),records=rows)
    if perf:
        result["cycles"] = cycles(prefix)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prefix", choices=["profile","direct","fields"], default="profile")
    parser.add_argument("--log", type=Path, default=build/"nl-profile.log")
    parser.add_argument("--cpu", type=int, default=min(os.sched_getaffinity(0)))
    parser.add_argument("--perf", action="store_true")
    parser.add_argument("--report-only", action="store_true")
    args = parser.parse_args()
    if not args.report_only:
        profile(args.prefix,args.cpu,args.perf)
    print(json.dumps(report(args.prefix,args.log,args.perf), indent=2, sort_keys=True))
