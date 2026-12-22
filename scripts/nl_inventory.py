#!/usr/bin/env python3
"""Compare the final HOL theorem in order with the individual replay diagnostics."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
from nl_summary import read, require

base = Path(__file__).resolve().parents[1] / "results"


def expected(group):
    cases = list(read(base / "nl-v4.tsv.gz"))
    if group in ("small", "mixed"):
        cases = [r for r in cases if int(r["leaves"]) <= 50]
    if group in ("mixed", "all"):
        extra = list(read(base / "nl-extras.tsv"))
        for route in ("legacy", "v4arc", "v4sharp"):
            cases += [r for r in extra if r["route"] == route]
    n = {"small": 1234, "mixed": 1294, "v4": 23182, "all": 23242}[group]
    require(len(cases) == len(set(r["record"] for r in cases)) == n, "reference records")
    return cases


def check(group, log):
    rows = expected(group)
    pos, done = 0, False
    h = hashlib.sha256()
    opener = gzip.open if log.suffix == ".gz" else open
    with opener(log,"rt",errors="replace") as f:
        for line in f:
            s = line.lstrip("# ").split()
            if not s or not s[0].startswith("NC_JOINED_"):
                continue
            require(not done, "extra output after NC_JOINED_TOTAL")
            if s[0] == "NC_JOINED_LEAF":
                require(pos < len(rows) and len(s) == 3 and int(s[1]) == pos, "position")
                row = rows[pos]
                require(s[2] == row["printed_digest"], f"printed conclusion for record {row['record']}")
                h.update(f"{row['record']}\t{s[2]}\n".encode())
                pos += 1
            else:
                require(s == ["NC_JOINED_TOTAL", str(len(rows))] and pos == len(rows), "leaf count")
                done = True
    require(done, "no final NC_JOINED_TOTAL")
    return dict(group=group, matched=pos, record_digest_tsv_sha256=h.hexdigest())


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("group", choices=["small", "mixed", "v4", "all"])
    p.add_argument("log", type=Path)
    args = p.parse_args()
    print(json.dumps(check(args.group, args.log), indent=2))
