#!/usr/bin/env python3
"""Materialize V4 jobs in global record order for a single HOL session."""
import argparse
import csv
from nl_jobs import build, job


def inputs(selection):
    with (build/"corpus.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    assert [int(r["record"]) for r in rows] == list(range(23242))
    chosen = [r for r in rows if r["route"] == "v4" and
              (selection == "v4" or int(r["leaves"]) <= 50)]
    assert len(chosen) == {"small":1234,"v4":23182}[selection]
    return chosen


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("selection", choices=["small","v4"])
    label = parser.parse_args().selection
    rows = inputs(label)
    with (build/f"join-{label}.tsv").open("w") as out:
        for r in rows:
            out.write(job(r))
    print(len(rows))
