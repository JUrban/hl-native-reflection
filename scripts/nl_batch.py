#!/usr/bin/env python3
"""Build a deterministic, disjoint schedule for V4. Each child has its own audit."""
import argparse
import csv
from pathlib import Path
from nl_jobs import job, build


def groups(rows):
    batch, leaves = [], 0
    for row in rows:
        n = int(row["leaves"])
        if batch and (len(batch) == 24 or leaves + n > 16000):
            yield batch
            batch, leaves = [], 0
        batch.append(row)
        leaves += n
    if batch:
        yield batch


def select(args):
    with (build/"corpus.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    rows = [r for r in rows if r["route"] == "v4" and
            args.min_leaves <= int(r["leaves"]) <= args.max_leaves]
    if args.ids:
        ids = set(map(int, Path(args.ids).read_text().split()))
        rows = [r for r in rows if int(r["record"]) in ids]
        assert len(rows) == len(ids)
    assert rows
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--min-leaves", type=int, default=1)
    parser.add_argument("--max-leaves", type=int, default=100000)
    parser.add_argument("--ids", help="whitespace-separated global indices")
    args = parser.parse_args()
    rows = select(args)
    batches = sorted(groups(rows),
                     key=lambda b: -sum(float(r["candle_seconds"]) for r in b))
    args.folder.mkdir()
    with (args.folder/"jobs.list").open("w") as manifest:
        for i, batch in enumerate(batches):
            name = f"job{i:04d}"
            (args.folder/name).write_text("".join(map(job, batch)))
            print(name, file=manifest)
    print(f"{len(rows)} V4 records in {len(batches)} groups")


if __name__ == "__main__":
    main()
