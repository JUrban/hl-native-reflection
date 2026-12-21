#!/usr/bin/env python3
"""Pair observed wall times with the selected upstream record timings."""
import csv
import json
from pathlib import Path
import re
import sys
from nl_jobs import build, example, family


def collect(path, expected):
    with (build / "corpus.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    records = []
    sources = []
    for line in Path(path).read_text(errors="replace").splitlines():
        words = re.sub(r"^# *", "", line).split()
        if words[:1] == ["NC_CASES"]:
            _, i, count, elapsed = words
            source = rows[int(i)]["source"]
            assert int(count) == sum(r["source"] == source for r in rows)
            sources.append(dict(source=source, cases=int(count), source_seconds=float(elapsed)))
        if words[:1] != ["NC_PROVED"]:
            continue
        _, i, case, size, tokens, setup, run, printed = words
        row = rows[int(i)]
        assert row["record"] == i and row["index"] == case and row["route"] == "v4"
        assert int(tokens) == 2*int(row["leaves"]) - 1
        assert row["source"] == sources[-1]["source"]
        assert re.fullmatch("[0-9a-f]{32}", printed)
        records.append(dict(record=int(i), index=int(case), source=row["source"],
                            sha256=row["sha256"], tokens=int(tokens), words=int(size),
                            prepare_seconds=float(setup), call_seconds=float(run),
                            upstream_candle_seconds=float(row["candle_seconds"])))
    assert [r["record"] for r in records] == expected
    return dict(sources=sources, records=records)


if __name__ == "__main__":
    print(json.dumps(collect(sys.argv[1], example + family), indent=2))
