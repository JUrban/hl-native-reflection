#!/usr/bin/env python3
"""Sample the ordinary records for the two source reconstruction proofs."""
import argparse
import csv
from itertools import groupby
import json
from pathlib import Path
import statistics
from nl_jobs import build, job, family
from nl_many import groups


def sample(routes=False):
    with (build/"corpus.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    v4 = [r for r in rows if r["route"] == "v4"]
    if routes:
        families = [list(g) for _,g in groupby(v4,key=lambda r:r["source"])]
        assert len(families) == len({g[0]["source"] for g in families}) == 752
        chosen = [r for g in families for r in ([g[0],g[-1]] if len(g)>=8 else [g[0]])]
        assert len(chosen) == 1075
        return chosen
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


def routes_report(log):
    tags = {"NC_ROUTE_OK","NC_BOX_COUNTS","NC_ROUTES_OK","NC_ROUTE_ERROR"}
    lines = (w for s in log.read_text(errors="replace").splitlines()
             if (w := s.lstrip("# ").split()) and w[0] in tags)
    chosen = sample(True)
    for row in chosen:
        assert next(lines) == ["NC_ROUTE_OK",row["record"],row["index"]]
    tag,b,s,r = next(lines)
    counts = dict(boxes=int(b),short=int(s),ordinary=int(r))
    assert tag == "NC_BOX_COUNTS" and sum(counts.values()) == len(chosen)
    assert min(counts.values()) >= 0
    assert next(lines) == ["NC_ROUTES_OK"] and next(lines,None) is None
    return dict(records=[int(row["record"]) for row in chosen],
                sources=len({row["source"] for row in chosen}), routes=counts)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--routes", action="store_true")
    p.add_argument("log", nargs="?", type=Path)
    args = p.parse_args()
    if args.log is None:
        rows = sample(args.routes)
        path = build / ("routes.tsv" if args.routes else "prepare.tsv")
        path.write_text("".join(job(r) for r in rows))
        print(len(rows))
    else:
        collect = routes_report if args.routes else report
        print(json.dumps(collect(args.log),indent=2))
