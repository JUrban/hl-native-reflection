#!/usr/bin/env python3
"""Check the joint run's event counts and graph jobs, without loading HOL.
The text events are evidence about the run. They never enter a proof.
"""
import argparse
from collections import Counter
import gzip
import json
from pathlib import Path
from tame_results import read_log
from tame_session import jobs, require, root

# A development transcript can contain earlier attempts. Record the successful
# stages once, and keep every graph event including refusals and failures.
prefixes = ("NC_PIN ", "NC_NONLINEAR_OK ", "NC_LP_TOTAL ",
            "NC_FLY_THROUGH general/the_kepler_conjecture.hl ",
            "NC_TAME_CALL ", "NC_PART", "NC_ARCHIVE_OK", "NC_GRAPH_REPLAY ",
            "NC_VM_AUDIT ", "NC_KEPLER_OK ")


def extract(source, dest):
    if source.resolve() == dest.resolve() or dest.suffix != ".gz":
        raise ValueError("use a separate .gz file for the events")
    with source.open(errors="replace") as f, gzip.GzipFile(dest, "wb", mtime=0) as out:
        for line in f:
            s = line.lstrip("# ").rstrip()
            if s.startswith(prefixes):
                out.write((s + "\n").encode())


def graph_case(p, path, workers):
    inventory = jobs(p)
    # Share the standalone parser's checks of job ids and retry sets.
    # Only the list of jobs is given here, never the old outcomes.
    def schedule(_):
        return [dict(job=row["job"]) for row in inventory], {}
    case = read_log(p, path, workers, combined=True, schedule=schedule)
    rows = case["jobs"]
    for row, old in zip(rows, inventory, strict=True):
        if row["method"] == old.get("method", "walk"):
            require(row["words"] == old["words"], f"case {p} job {row['job']} size")
    return dict(case=p, jobs=len(rows), methods=dict(Counter(r["method"] for r in rows)),
                refusals=sum(len(r.get("refusals", [])) for r in rows),
                parts_and_join_s=case["parts_and_join_s"],
                success_call_s=round(sum(r["call_s"] for r in rows), 6))


def check(path):
    if not __debug__:
        raise ValueError("run with Python assertions enabled")
    pin = (root / "kernel/bootstrap.sha256").read_text().strip()
    with gzip.open(path, "rt") as f:
        marks = [line.split() for line in f if not line.startswith("NC_PART")]
    require(len(marks) == 9, "stage count")
    table = marks[4]
    require(table[:3] == ["NC_TAME_CALL", "table", "948"] and
            len(table) == 4 and float(table[3]) > 0, "table observation")
    require(marks == [["NC_PIN", pin], "NC_NONLINEAR_OK 23242 812 541 3 5735".split(),
                      "NC_LP_TOTAL 39 19715 43078".split(),
                      "NC_FLY_THROUGH general/the_kepler_conjecture.hl 3 5735".split(),
                      table, ["NC_ARCHIVE_OK"], "NC_GRAPH_REPLAY 4 15990".split(),
                      "NC_VM_AUDIT 5735 15990".split(), "NC_KEPLER_OK 3 5735 15990".split()],
            "unexpected joint milestones")
    with gzip.open(path, "rt") as f:
        starts = [line.split() for line in f if line.startswith("NC_PARTS_BEGIN ")]
    require([int(s[1]) for s in starts] == list(range(4)), "case order")
    workers = int(starts[0][2])
    cases = [graph_case(p, path, workers) for p in range(4)]
    total = sum(c["jobs"] for c in cases) + 1
    require(total == 15990, "graph observation count")
    return dict(axioms=3, nonlinear_observations=5735, graph_observations=total,
                workers=workers, table_s=float(table[3]), cases=cases)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("events", type=Path)
    cli.add_argument("--from-log", type=Path, help="first extract the events from this HOL log")
    args = cli.parse_args()
    if args.from_log:
        extract(args.from_log, args.events)
    print(json.dumps(check(args.events), indent=2))
