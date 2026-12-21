#!/usr/bin/env python3
"""Materialize the selected stored certificates for the in-prover replay."""
import csv
import hashlib
from pathlib import Path

build = Path(__file__).resolve().parents[1] / "build"
example = [10171]
family = list(range(13067, 13075))


def job(row):
    assert row["route"] == "v4"
    raw = (build / row["certificate"]).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == row["sha256"]
    return "\t".join((row["record"], row["source"], row["index"],
                      " ".join(str(int(t)) for t in raw.split()))) + "\n"


def main():
    with (build / "corpus.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    for source, ids in [("prep-8631418063", example), ("prep-QZECFIC wt0", family)]:
        assert [int(r["record"]) for r in rows if r["source"] == source] == ids
        assert [int(rows[i]["index"]) for i in ids] == list(range(len(ids)))
    (build / "examples.tsv").write_text("".join(job(rows[i]) for i in example + family))


if __name__ == "__main__":
    main()
