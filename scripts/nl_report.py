#!/usr/bin/env python3
"""Audit the V4 logs and input schedules. A case must belong to a closed batch."""
import argparse
from collections import Counter
import csv
from pathlib import Path
import re
import sys
from nl_jobs import build, job


def completed(path, rows, counts):
    schedule = {}
    for line in path.read_text().splitlines(keepends=True):
        i = int(line.partition("\t")[0])
        assert i >= 0 and i not in schedule and job(rows[i]) == line
        schedule[i] = rows[i]
    log = path.with_suffix(".log")
    if not log.exists():
        return {}
    accepted, failed = {}, set()
    marker = None
    source = None
    for line in log.read_text(errors="replace").splitlines():
        if line.startswith("NC_CASES "):
            _, rid, n, _ = line.split()
            source = schedule[int(rid)]["source"]
            assert int(n) == counts[source]
        elif line.startswith("NC_FAILED "):
            i = int(line.split()[1])
            assert i in schedule and i not in failed
            failed.add(i)
        elif line.startswith("NC_PROVED "):
            _, rid, index, words, tokens, setup, run, printed = line.split()
            i = int(rid)
            row = schedule[i]
            assert i not in accepted and i not in failed and row["source"] == source
            assert index == row["index"] and row["route"] == "v4" and row["record"] == rid
            assert int(tokens) == 2*int(row["leaves"]) - 1 and int(words) > 0
            assert float(setup) >= 0 and float(run) >= 0 and re.fullmatch("[0-9a-f]{32}", printed)
            accepted[i] = (rid, row["source"], index, row["leaves"], words, setup, run,
                           row["candle_seconds"], row["sha256"], printed)
        elif line.startswith("NC_CHECKED "):
            assert marker is None
            marker = list(map(int, line.split()[1:]))
        elif line.startswith("NC_ABORT "):
            return {}
    if marker is None:
        return {}
    assert marker == [len(accepted), len(failed)]
    assert accepted.keys() | failed == schedule.keys() and accepted.keys().isdisjoint(failed)
    return accepted


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folders", nargs="+", type=Path)
    parser.add_argument("--remaining", type=Path, help="write unchecked V4 IDs and allow partial coverage")
    parser.add_argument("--table", type=Path, required=True)
    args = parser.parse_args()
    with (build/"corpus.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    counts = Counter(r["source"] for r in rows)
    results = {}
    for folder in args.folders:
        for name in (folder/"jobs.list").read_text().splitlines():
            assert re.fullmatch("job[0-9]+", name)
            batch = completed(folder/name, rows, counts)
            assert results.keys().isdisjoint(batch), f"duplicate proven record in {name}"
            results.update(batch)
    todo = {int(r["record"]) for r in rows if r["route"] == "v4"} - results.keys()
    print(f"{len(results)} records in audited batches, {len(todo)} V4 remaining")
    if args.remaining:
        args.remaining.write_text("".join(f"{i}\n" for i in sorted(todo)))
    elif todo:
        sys.exit("incomplete V4 coverage")
    with args.table.open("w") as out:
        writer = csv.writer(out, delimiter="\t", lineterminator="\n")
        writer.writerow("record source index leaves words prepare_s call_s upstream_s sha256 printed_digest".split())
        for i in sorted(results):
            writer.writerow(results[i])


if __name__ == "__main__":
    main()
