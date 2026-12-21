#!/usr/bin/env python3
"""Check all exceptional results against the manifest and observation counts."""
import argparse
import csv
import hashlib
from pathlib import Path
import re
from corpus import SHARP
from arc_search import expected
from nl_jobs import build


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("logs", nargs="+", type=Path)
    parser.add_argument("--table", required=True, type=Path)
    args = parser.parse_args()
    with (build / "corpus.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    jobs, results = {}, {}
    for route in ["legacy", "v4arc", "v4sharp"]:
        for line in (build / f"{route}.tsv").read_text().splitlines():
            i, name, actual, *paths = line.split("\t")
            g = int(i)
            row = rows[g]
            assert (i, name, actual, "0") == (row["record"], row["source"], row["route"], row["index"])
            assert route == actual and g not in jobs
            count = {"legacy": 0, "v4arc": 1 + expected.get(i, 0), "v4sharp": SHARP.get(g, 0)}[route]
            hashes = [hashlib.sha256((build / "s2n-bignum" / p).read_bytes()).hexdigest() for p in paths]
            assert len(paths) == count
            jobs[g] = (count + int(route == "v4sharp"), ",".join(hashes))
    assert set(jobs) == {i for i, row in enumerate(rows) if row["route"] != "v4"}
    for log in args.logs:
        group = set()
        for line in log.read_text(errors="replace").splitlines():
            if line.startswith("NC_AUX "):
                _, i, route, n, seconds, digest = line.split()
                g = int(i)
                row = rows[g]
                calls, hashes = jobs[g]
                assert g not in results and route == row["route"] and calls == int(n)
                assert float(seconds) >= 0 and re.fullmatch(r"[a-f0-9]{32}", digest)
                group.add(g)
                results[g] = (g, row["source"], route, n, seconds, row["candle_seconds"], hashes, digest)
            elif line.startswith("NC_EXTRA "):
                assert len(group) == int(line.split()[1])
                assert len({rows[g]["route"] for g in group}) == 1
                group.clear()
        assert not group
    assert set(jobs) == set(results) and len(results) == 60
    assert sum(int(row[3]) for row in results.values()) == 22
    with args.table.open("w") as out:
        writer = csv.writer(out, delimiter="\t", lineterminator="\n")
        writer.writerow("record source route calls elapsed_s upstream_s sha256 printed_digest".split())
        for g in sorted(results):
            writer.writerow(results[g])


if __name__ == "__main__":
    main()
