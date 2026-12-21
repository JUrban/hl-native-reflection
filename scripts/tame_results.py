#!/usr/bin/env python3
"""Cross-check a completed parts log and collect per-call wall times."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
from tame_tree import pops, finals, build, work


def read_log(p, log, workers):
    base = work / f"p{p}"
    paths = [base.with_suffix(ext) for ext in (".tree", ".parts", ".archive")]
    paths.append(build / "vm.bin")
    hashes = {}
    for path in paths:
        h = sha256()
        with path.open("rb") as f:
            for buf in iter(lambda: f.read(1048576), b""):
                h.update(buf)
        hashes[path.name] = h.hexdigest()
    lines = paths[1].read_text().splitlines()
    assert len(lines) % 3 == 0
    rows = []
    for i in range(0, len(lines), 3):
        q,branch,n,*xs = map(int, lines[i].split())
        assert q == p and branch in (0,1) and len(xs) % 2 == 0
        hints = lines[i+1].count("|") + 1 if lines[i+1] else 0
        rows.append(dict(job=i//3, branch=bool(branch), depth=len(xs)//2,
                         hints=hints, planned_pops=1 if branch else n))
    assert sum(r["hints"] for r in rows) == finals[p]
    assert sum(r["planned_pops"] for r in rows) == pops[p]
    marker, table, total = None, None, None
    with log.open(errors="replace") as f:
        for line in f:
            line = re.sub(r"^# *", "", line)
            if line.startswith("NC_TAME_CALL table "):
                assert table is None and int(line.split()[2]) == 948
                table = float(line.split()[3])
            if line.startswith("NC_PART "):
                _,i,n,setup,call = line.split()
                row = rows[int(i)]
                assert int(i) >= 0 and "words" not in row and int(n) > 0
                row.update(words=int(n), prepare_s=float(setup), call_s=float(call))
            if line.startswith("NC_PART_COUNT "):
                assert marker is None
                marker = list(map(int, line.split()[1:]))
            if line.startswith("NC_PARTS_OK "):
                assert total is None and list(map(int,line.split()[1:3])) == [p,len(rows)]
                total = float(line.split()[3])
            if line.startswith(("NC_PART_FAILED", "Error:", "Error in included", "Exception:")):
                raise RuntimeError(line)
    assert marker == [len(rows),0] and total and table
    assert all(r["call_s"] >= 0 and r["prepare_s"] >= 0 for r in rows)
    return dict(case=p, workers=workers, table_s=table, parts_and_join_s=total,
                files_sha256=hashes, jobs=rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", type=int, choices=range(4))
    parser.add_argument("workers", type=int)
    args = parser.parse_args()
    log = work/f"parts-{args.case}.log"
    print(json.dumps(read_log(args.case, log, args.workers), indent=2))
