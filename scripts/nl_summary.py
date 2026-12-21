#!/usr/bin/env python3
"""Verify coverage and pair measurements with the selected upstream table."""
import argparse
import csv
from decimal import Decimal
import gzip
import hashlib
import json
from pathlib import Path
import re
from nl_jobs import build


def read(path):
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rt") as f:
        yield from csv.DictReader(f, delimiter="\t")


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def seconds(value):
    x = Decimal(value)
    require(x.is_finite() and x >= 0, "invalid elapsed time")
    return x


def summarize(rows, key):
    paired = [r for r in rows if r["upstream_s"]]
    result = dict(records=len(rows), calls=sum(int(r.get("calls", 1)) for r in rows),
                  paired=len(paired))
    for label in (["prepare_s", "call_s"] if key == "v4" else ["elapsed_s"]):
        result[label] = float(sum(seconds(r[label]) for r in rows))
    if paired:
        actual = sum(seconds(r["prepare_s"]) + seconds(r["call_s"]) if key == "v4"
                     else seconds(r["elapsed_s"]) for r in paired)
        reference = sum(seconds(r["upstream_s"]) for r in paired)
        result["paired_wall_s"] = float(actual)
        result["paired_upstream_s"] = float(reference)
    if key == "v4":
        result["leaves"] = sum(int(r["leaves"]) for r in rows)
        result["max_program_words"] = max(int(r["words"]) for r in rows)
    return result


def report(v4, extras):
    path = build / "corpus.tsv"
    expected = json.loads((build.parent / "results/nl-inventory.json").read_text())
    require(hashlib.sha256(path.read_bytes()).hexdigest() == expected["inventory_sha256"],
            "rerun make corpus and compare the inventory")
    records = list(read(path))
    data = {k: [] for k in expected["routes"]}
    seen = set()
    for filename, ordinary in [(v4, True), (extras, False)]:
        for row in read(filename):
            i = int(row["record"])
            require(0 <= i < len(records) and i not in seen, f"invalid index {i}")
            seen.add(i)
            src = records[i]
            key = src["route"]
            require((key == "v4") == ordinary and row.get("route", "v4") == key, f"route {i}")
            require(src["source"] == row["source"] and src["candle_seconds"] == row["upstream_s"],
                    f"metadata {i}")
            require(re.fullmatch(r"[a-f0-9]{32}", row["printed_digest"]), f"printer digest {i}")
            if ordinary:
                require(all(src[k] == row[k] for k in ["index", "leaves", "sha256"]), f"input {i}")
                require(0 < int(row["words"]) <= 1048576, f"program size {i}")
            data[key].append(row)
    require(len(seen) == len(records), "missing rows")
    require({k:len(v) for k,v in data.items()} == expected["routes"], "route counts")
    routes = {k:summarize(v,k) for k,v in data.items()}
    groups = {}
    lo = 1
    for hi in [1,50,500,1150,max(int(r["leaves"]) for r in data["v4"])]:
        members = [r for r in data["v4"] if lo <= int(r["leaves"]) <= hi]
        groups[f"{lo}-{hi}"] = summarize(members, "v4")
        lo = hi + 1
    require(sum(v["calls"] for v in routes.values()) == 23204, "observation counts")
    return dict(records=len(seen), observations=sum(v["calls"] for v in routes.values()),
                routes=routes, v4_leaves=groups, corpus_sha256=expected["inventory_sha256"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("v4", type=Path)
    parser.add_argument("extras", type=Path)
    args = parser.parse_args()
    print(json.dumps(report(args.v4, args.extras), sort_keys=True, indent=2))
