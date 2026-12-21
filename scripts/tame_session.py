#!/usr/bin/env python3
"""Check the first combined session against all four stored job inventories.
Run on the filtered event log, without a build directory or HOL. No import
of results from this script is possible in the proof driver.
"""
from collections import Counter
import gzip
import json
from pathlib import Path

root = Path(__file__).resolve().parents[1]
results = root / "results"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def jobs(p):
    fn = results / f"tame-parts{p}.json"
    with (fn.open() if p in (0, 1) else gzip.open(str(fn)+".gz","rt")) as f:
        data = json.load(f)
    require(data["case"] == p, "case")
    rows = data["jobs"]
    require([j["job"] for j in rows] == list(range(len(rows))), "job order")
    return rows


def case(events, p):
    rows = jobs(p)
    pending = set(range(len(rows)))
    refused = set()
    seen = failures = 0
    elapsed = 0
    while pending or refused or seen:
        tag, *w = next(events)
        if tag == "NC_PART_COUNT":
            require(not pending and [seen,len(refused)] == list(map(int,w)), "round counts")
            pending, refused, seen = refused, set(), 0
            continue
        i = int(w[0])
        require(i in pending, f"case {p} job {i} out of order or duplicated")
        pending.remove(i)
        if tag in ("NC_PART_DEFER","NC_PART_FAILED"):
            refused.add(i)
            failures += 1
            continue
        require(tag == "NC_PART" and int(w[1]) == rows[i]["words"], "program size")
        prep, call = map(float,w[2:])
        require(prep >= 0 and call >= 0, "time")
        if p in (2,3):
            # The first two per-case reports are from separate, earlier runs.
            require((prep,call) == (rows[i]["prepare_s"],rows[i]["call_s"]), "time mismatch")
        elapsed += call
        seen += 1
    require(failures == sum(len(j.get("refusals",[])) for j in rows), "retries")
    return dict(case=p, jobs=len(rows), branches=sum(j["branch"] for j in rows),
                planned_pops=sum(j["planned_pops"] for j in rows),
                final_visits=sum(j["hints"] for j in rows),
                methods=dict(Counter(j.get("method","walk") for j in rows)),
                refusals=failures, success_call_s=round(elapsed,6))


def check(events):
    pin = (root/"kernel/bootstrap.sha256").read_text().strip()
    require(next(events) == ["NC_PIN",pin], "kernel pin")
    tag,what,n,seconds = next(events)
    require([tag,what,n] == ["NC_TAME_CALL","table","948"] and float(seconds)>0, "table")
    # The hexagons preceded the pentagons in the interactive session.
    cases = [case(events,p) for p in (0,1,3,2)]
    total = sum(r["jobs"] for r in cases)+1
    require(next(events) == ["NC_ARCHIVE_OK"], "archive")
    require(next(events) == ["NC_GRAPH_REPLAY","4",str(total)], "audit count")
    require(next(events,None) is None, "trailing events")
    return dict(table_s=float(seconds),cases=cases,observations=total)


if __name__ == "__main__":
    with gzip.open(results/"tame-session.log.gz","rt") as f:
        print(json.dumps(check(iter(line.split() for line in f)),indent=2))
