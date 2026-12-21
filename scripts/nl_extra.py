#!/usr/bin/env python3
"""Materialize the three exceptional source lists and certificate paths."""
import csv
from pathlib import Path
from nl_jobs import build
from arc_search import expected
from corpus import SHARP


def main():
    with (build/"corpus.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    for route, count in (("legacy", 51), ("v4arc", 4), ("v4sharp", 5)):
        jobs = []
        for i, row in enumerate(rows):
            if row["route"] != route:
                continue
            assert row["index"] == "0" and row["record"] == str(i)
            files = []
            if route == "v4arc":
                files = [f"../../data/arc/{i}{s}.tokens" for s in [""] +
                         [f"_s{j}" for j in range(expected[str(i)])]]
            if route == "v4sharp":
                files = [f"../certs/{i}_c{j+1}.tokens" for j in range(SHARP[i])]
            assert all((build/"s2n-bignum"/path).is_file() for path in files)
            jobs.append("\t".join([str(i), row["source"], route, *files]) + "\n")
        assert len(jobs) == count
        (build/f"{route}.tsv").write_text("".join(jobs))


if __name__ == "__main__":
    main()
