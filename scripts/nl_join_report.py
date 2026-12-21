#!/usr/bin/env python3
"""Check all source indices, token counts, ordered groups and final join."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from nl_join import inputs, build, job


def report(selection, log):
    rows = inputs(selection)
    data = build/f"join-{selection}.tsv"
    with data.open("rb") as f:
        h = sha256()
        for row in rows:
            line = f.readline()
            assert line == job(row).encode()
            h.update(line)
        assert not f.read(1)
    records, groups = [], {}
    done, routes = None, None
    with log.open(errors="replace") as f:
        for line in f:
            s = line.lstrip("# ").split()
            if s and s[0] == "NC_BOX_COUNTS":
                assert done is not None and routes is None and len(s) == 4
                counts = list(map(int,s[1:]))
                assert min(counts) >= 0 and sum(counts) == len(rows)
                routes = dict(zip(("boxes","short","ordinary"),counts))
            if not s or not s[0].startswith("NC_JOIN_"):
                continue
            assert done is None
            if s[0] == "NC_JOIN_INPUT":
                _,i,j,n,t = s
                row = rows[len(records)]
                assert i == row["record"] and j == row["index"]
                assert int(n) == 2*int(row["leaves"])-1 and float(t) >= 0
                records.append((int(i),int(n),float(t)))
            elif s[0] == "NC_JOIN_GROUP":
                _,k,i,m,n,w,p,t = s
                assert int(k) not in groups and int(w) > 0 and min(float(p),float(t)) >= 0
                groups[int(k)] = dict(first=int(i),count=int(m),tokens=int(n),words=int(w),
                                      program_s=float(p),observation_s=float(t))
            else:
                assert s[0] == "NC_JOIN_OK"
                _,m,n,t = s
                assert int(m) == len(rows) == len(records) and int(n) == len(groups)
                done = float(t)
    assert done and done > 0
    ordered = []
    pos = 0
    for i in range(len(groups)):
        g = groups[i]
        m = g["count"]
        block = records[pos:pos+m]
        assert 1 <= m <= 8 and len(block) == m and g["first"] == block[0][0]
        assert g["tokens"] == sum(n for _,n,_ in block)
        assert m == 1 or g["tokens"] <= 8192
        g["source_s"] = round(sum(t for _,_,t in block),6)
        ordered.append(g)
        pos += m
    assert pos == len(rows)
    return dict(group=selection, records=pos, observations=len(groups), wall_s=done,
                tsv_sha256=h.hexdigest(), vm_sha256=sha256((build/"vm.bin").read_bytes()).hexdigest(),
                **({} if routes is None else dict(routes=routes)), groups=ordered)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("group", choices=["small","v4"])
    parser.add_argument("log",type=Path)
    args = parser.parse_args()
    print(json.dumps(report(args.group,args.log),indent=2))
