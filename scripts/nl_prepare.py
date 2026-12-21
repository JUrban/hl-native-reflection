#!/usr/bin/env python3
"""Sample the ordinary records for the two source reconstruction proofs."""
import csv
import json
from pathlib import Path
import statistics
import sys
from nl_jobs import build, job, family
from nl_many import groups


def sample():
    with (build/"corpus.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    v4 = [r for r in rows if r["route"] == "v4"]
    ids = {int(r["record"]) for group in groups().values() for r in group}
    ids.update(family)
    ids.update((8831,13504,16608))
    ids.update(int(v4[i*(len(v4)-1)//31]["record"]) for i in range(32))
    return [rows[i] for i in sorted(ids)]


def report(log):
    data = log.read_text(errors="replace").splitlines()
    lines = (s.lstrip("# ").split() for s in data if s.lstrip("# ").startswith("NC_PREPARE"))
    results = []
    for k,row in enumerate(sample()):
        r = dict(record=int(row["record"]))
        for name in (["standard","direct"] if k % 2 == 0 else ["direct","standard"]):
            tag,i,method,t = next(lines)
            assert tag == "NC_PREPARE" and method == name and i == row["record"] and float(t)>0
            r[name] = float(t)
        results.append(r)
    assert next(lines) == ["NC_PREPARE_OK"] and next(lines,None) is None
    return dict(records=results, median_ratio=statistics.median(r["direct"]/r["standard"]
                for r in results), totals={m:round(sum(r[m] for r in results),6)
                for m in ["standard","direct"]})


if __name__ == "__main__":
    if len(sys.argv) == 1:
        rows = sample()
        (build/"prepare.tsv").write_text("".join(job(r) for r in rows))
        print(len(rows))
    else:
        print(json.dumps(report(Path(sys.argv[1])),indent=2))
