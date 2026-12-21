#!/usr/bin/env python3
"""Select deterministic groups of eight small trees from the pinned corpus."""
from collections import Counter
import csv
from nl_jobs import build, job


def groups():
    with (build/"corpus.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    small = [r for r in rows if r["route"] == "v4" and int(r["leaves"]) <= 50]
    source = Counter(r["source"] for r in small).most_common(1)[0][0]
    assert len(small) == 1234
    return dict(single=[r for r in small if r["leaves"] == "1"][:8],
                family=[r for r in small if r["source"] == source][:8])


if __name__ == "__main__":
    for name,rows in groups().items():
        assert len(rows) == 8
        (build/f"many-{name}.tsv").write_text("".join(job(r) for r in rows))
