#!/usr/bin/env python3
"""Cross-check a completed parts log and collect per-call wall times."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
from tame_tree import pops, finals, build, work


def read_log(p, log, workers, combined=False):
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
    active, started = not combined, set()
    with log.open(errors="replace") as f:
        for line in f:
            line = re.sub(r"^# *", "", line)
            if line.startswith("NC_TAME_CALL table "):
                assert table is None and int(line.split()[2]) == 948
                table = float(line.split()[3])
            if line.startswith("NC_PARTS_BEGIN "):
                _, i, n = line.split()
                assert int(i) in range(4) and i not in started and int(n) == workers
                started.add(i)
                active = int(i) == p
            if line.startswith(("NC_PART_FAILED", "Error:", "Error in included", "Exception:")):
                raise RuntimeError(line)
            if not active:
                continue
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
    if combined:
        assert started == set("0123")
    elif started:
        assert started == {str(p)}
    assert marker == [len(rows),0] and total and table
    assert all(r["call_s"] >= 0 and r["prepare_s"] >= 0 for r in rows)
    return dict(case=p, workers=workers, table_s=table, parts_and_join_s=total,
                files_sha256=hashes, jobs=rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=["0", "1", "2", "3", "all"])
    parser.add_argument("workers", type=int)
    args = parser.parse_args()
    log = work/f"parts-{args.case}.log"
    if args.case == "all":
        cases = [read_log(p, log, args.workers, True) for p in range(4)]
        observations = 1 + sum(len(c["jobs"]) for c in cases)
        marker = f"NC_GRAPH_REPLAY 4 {observations}"
        assert [line.lstrip("# ").rstrip() for line in log.read_text(errors="replace").splitlines()
                if line.lstrip("# ").startswith("NC_GRAPH_REPLAY ")] == [marker]
        table = cases[0]["table_s"]
        for case in cases:
            assert case["table_s"] == table
            del case["table_s"]
        assert any(line.lstrip("# ").rstrip() == "NC_ARCHIVE_OK"
                   for line in log.read_text(errors="replace").splitlines())
        result = dict(observations=observations, table_s=table, cases=cases,
                      archive_sha256=sha256((work/"complete.archive").read_bytes()).hexdigest())
    else:
        result = read_log(int(args.case), log, args.workers)
    print(json.dumps(result, indent=2))
