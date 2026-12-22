#!/usr/bin/env python3
"""Compare the LP replay log to the pinned inventory. No proof input."""
import argparse
import csv
import json
from pathlib import Path
import math
import re


def report(path, partial, baseline=False):
    source = Path(__file__).resolve().parents[1] / "results/lp.tsv"
    with source.open() as f:
        inventory = {row["shard"]: (int(row["roots"]), int(row["leaves"]))
                     for row in csv.DictReader(f, delimiter="\t")}
    rows = {}
    total = None
    with path.open(errors="replace") as f:
        for line in f:
            m = re.fullmatch(r"(?:# *)?NC_LP_(REUSE|SUM|FILE|TOTAL) (.+)", line.strip())
            if not m:
                continue
            kind, data = m.groups()
            if kind == "TOTAL":
                if total is not None:
                    raise ValueError("duplicate total")
                total = list(map(int, data.split()))
                continue
            name, *values = data.split()
            shard = name.removesuffix(".tar.gz" if name == "hard_7.tar.gz" else ".dat")
            if shard not in inventory:
                raise ValueError(name)
            row = rows.setdefault(shard, {})
            if kind in row:
                raise ValueError(f"{name}: duplicate {kind}")
            row[kind] = values
    records = []
    for shard, row in rows.items():
        if partial and "FILE" not in row:
            continue
        r, l, *times = row["FILE"]
        if (int(r), int(l)) != inventory[shard]:
            raise ValueError(f"{shard}: inventory mismatch")
        hits, misses = map(int, row["REUSE"])
        if baseline and (hits, misses) != (0, 0):
            raise ValueError(f"{name}: product cache enabled in baseline")
        sums, = map(float, row["SUM"])
        generate, rest, verify, wall = map(float, times)
        if not (0 <= sums <= rest + .001 and 0 <= generate and
                generate + rest <= verify + .001 and verify <= wall + .001
                and math.isfinite(wall) and hits >= 0 and (baseline or misses > 0)):
            raise ValueError(f"{shard}: timings or reuse")
        records.append(dict(shard=shard, roots=int(r), leaves=int(l), hits=hits,
                            misses=misses, rows_s=generate, sums_s=sums,
                            terminal_excl_rows_s=rest, verifier_s=verify, elapsed_s=wall))
    if not records:
        raise ValueError("no complete files")
    summary = {k: round(sum(x[k] for x in records), 6) for k in records[0] if k != "shard"}
    counts = [len(records), summary["roots"], summary["leaves"]]
    if total is not None and counts != total:
        raise ValueError("log total")
    if not partial and (total != [39, 19715, 43078] or rows.keys() != inventory.keys()):
        raise ValueError("incomplete LP run")
    return dict(files=len(records), summary=summary, records=records)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("log", type=Path)
    cli.add_argument("--partial", action="store_true", help="allow unfinished runs")
    cli.add_argument("--baseline", action="store_true", help="require disabled product cache")
    args = cli.parse_args()
    print(json.dumps(report(args.log, args.partial, args.baseline), indent=2))
