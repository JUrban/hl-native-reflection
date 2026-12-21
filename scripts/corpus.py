#!/usr/bin/env python3
"""Join the two upstream NL runs and inspect split streams. This proves nothing."""
import csv
from collections import Counter
import hashlib
import json
import lzma
from pathlib import Path
import re

BUILD = Path(__file__).resolve().parents[1] / "build"
REPORTS = BUILD / "fly/nl-fleet-v4/reports"
SHARP = {13158: 0, 13075: 0, 11959: 1, 13077: 2, 11966: 3}


def require(condition, label):
    if not condition:
        raise ValueError(label)


def load_run(name):
    with lzma.open(REPORTS / f"{name}.jsonl.xz") as lines:
        run = {}
        for line in lines:
            r = json.loads(line)
            g = int(r["global_index"])
            require(g not in run, f"{name} duplicate record {g}")
            run[g] = r
        return run


def check_record(g, row, r, route):
    require(r["source"] == row["source"] and r["index"] == int(row["index"])
            and r["digest"] == row["digest"] and r["status"] == row["status"] == "proved"
            and r.get("route", "v1") == route and "hyps=0 target=yes" in r["marker"],
            f"metadata mismatch at {g}")


def inspect(path, nfun):
    raw = path.read_bytes()
    pending = peak = 1
    leaves = 0
    for t in map(int, raw.split()):
        require(pending and -6 <= t < nfun, path)
        if t < 0:
            pending += 1
            peak = max(peak, pending)
        else:
            pending -= 1
            leaves += 1
    require(pending == 0, path)
    return dict(certificate=str(path.relative_to(BUILD)),
                sha256=hashlib.sha256(raw).hexdigest(),
                leaves=leaves, max_pending=peak, size=len(raw))


def inventory():
    original = load_run("results")
    replacements = load_run("results-recert")
    with (REPORTS / "final.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    with (REPORTS.parent / "data/all_parameters.tsv").open() as f:
        params = list(csv.reader(f, delimiter="\t"))
    require([[r["global"], r["source"], r["index"]] for r in rows] == params,
            "parameter list")
    require(len(rows) == 23242 and set(original) == set(range(len(rows))), "record keys")
    require(len({(r["source"], r["index"]) for r in rows}) == len(rows), "source keys")
    require(set(replacements) == {int(r["global"]) for r in rows
                                  if r["route"] in ("v1", "v2", "v3")}, "replacements")
    for g, row in enumerate(rows):
        require(int(row["global"]) == g, g)
        route = row["route"]
        check_record(g, row, original[g], route)
        recert = g in replacements
        r = replacements[g] if recert else original[g]
        check_record(g, row, r, "v4" if recert else route)
        result = dict(record=g, source=r["source"], index=r["index"], digest=r["digest"],
                      original_route=route, original_seconds=original[g].get("prove_seconds"),
                      route=r["route"], candle_seconds=r.get("prove_seconds"))
        if r["route"] == "v4":
            directory = "certs-recert/certs-results-recert" if recert else "certs"
            stats = inspect(BUILD / directory / f"{g}.tokens", r["nfun"])
            require(stats["leaves"] == r["leaves"], f"leaf count at {g}")
            m = re.search(r"\btokens=([0-9]+)\b", r["marker"])
            require(m and int(m[1]) == 2 * stats["leaves"] - 1, f"token count at {g}")
            result.update(stats)
        else:
            require(route in ("legacy", "v4sharp", "v4arc"), g)
        yield result


def main():
    records = list(inventory())
    certs = [r for r in records if r["route"] == "v4"]
    routes = Counter(r["route"] for r in records)
    require(routes == {"v4": 23182, "v4sharp": 5, "v4arc": 4, "legacy": 51}, routes)
    require({r["record"] for r in records if r["route"] == "v4sharp"} == set(SHARP),
            "sharp cases")
    require(all((BUILD / f"certs/{g}_c{i}.tokens").is_file()
                for g, n in SHARP.items() for i in range(1, n+1)), "sharp sub-box files")
    with (BUILD / "corpus.tsv").open("w") as f:
        out = csv.DictWriter(f, fieldnames=records[0].keys(), delimiter="\t", lineterminator="\n")
        out.writeheader()
        out.writerows(records)
    print(json.dumps(dict(records=len(records), sources=len({r["source"] for r in records}),
                          original_routes=Counter(r["original_route"] for r in records),
                          routes=routes, missing_times=sum(r["candle_seconds"] is None for r in records),
                          v4=dict(leaves=sum(r["leaves"] for r in certs),
                                  largest=max(r["leaves"] for r in certs),
                                  peak_pending=max(r["max_pending"] for r in certs),
                                  bytes=sum(r["size"] for r in certs),
                                  candle_seconds=round(sum(r["candle_seconds"] for r in certs), 2)),
                          inventory_sha256=hashlib.sha256((BUILD / "corpus.tsv").read_bytes()).hexdigest()),
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
