#!/usr/bin/env python3
"""Materialize contiguous graph jobs. The proof checks each range and join."""
import argparse
import ast
import lzma
import re
import subprocess as sp
from tame_tree import pops, finals, build, work, pin


def read(p):
    name = f"hints{p}.ml" if p < 2 else f"rn_hints{p}.ml.xz"
    raw = sp.check_output(["git", "show", f"{pin}:tame-candle/proof/{name}"], cwd=build/"fly")
    text = (lzma.decompress(raw) if p >= 2 else raw).decode()
    hints = [(int(k), list(map(int, vs.split(";"))))
             for k, vs in re.findall(r"\((\d+),\[([\d;]+)\]\)", text)]
    graphs = [ast.literal_eval(g.replace(";", ",")) for g in
              re.findall(r"\[\[\d+;[\[\]\d;]*?\]\]", text)]
    assert len(hints) == finals[p] and len(graphs) == [9,1253,16080,2373][p]
    assert set(k for k, _ in hints) == set(range(len(graphs)))
    return graphs, hints


def schedule(p, budget, limit):
    sp.run(["gcc", "-O3", build.parent/"scripts/plan_tree.c", "-o", work/"plan"], check=True)
    with (work/f"p{p}.tree").open("rb") as f:
        lines = sp.check_output([work/"plan", str(budget), str(limit)], text=True, stdin=f).splitlines()
    nodes = {}
    for j, line in enumerate(lines):
        start, width, offset, n, size, *parent = map(int, line.split())
        key = tuple(parent+[start]) if j+1 < len(lines) else ()
        assert key not in nodes
        nodes[key] = (width,offset,n,size)
    assert nodes[()] == (0,0,finals[p],pops[p])
    rows = []
    for key in sorted(nodes):
        width,offset,n,size = nodes[key]
        branch = n > limit or size > budget
        assert branch == (key+(0,) in nodes)
        path = [(key[i], nodes[key[:i+1]][0]) for i in reversed(range(len(key)))]
        rows.append((path,branch,offset,n,size))
    assert sum(1 if b else size for _,b,_,_,size in rows) == pops[p]
    assert sum(n for _,b,_,n,_ in rows if not b) == finals[p]
    return rows


def nums(ns):
    return " ".join(map(str, ns))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", type=int, choices=range(4))
    parser.add_argument("--nodes", type=int, default=400000)
    parser.add_argument("--hints", type=int, default=300)
    parser.add_argument("--archive-only", action="store_true",
                        help="read just the archive from the upstream hint file")
    args = parser.parse_args()
    p = args.case
    graphs, hints = read(p)
    with (work/f"p{p}.archive").open("w") as out:
        for graph in graphs:
            print(",".join(map(nums, graph)), file=out)
    if args.archive_only:
        print(f"p={p} graphs={len(graphs)}")
        return
    rows = schedule(p, args.nodes, args.hints)
    with (work/f"p{p}.parts").open("w") as out:
        for path,branch,offset,n,size in rows:
            hs = [] if branch else hints[offset:offset+n]
            ids = sorted(set(k for k,_ in hs))
            indices = {k:i for i,k in enumerate(ids)}
            print(nums([p,int(branch),size]+[i for pair in path for i in pair]), file=out)
            print("|".join(nums([indices[k]]+vs) for k,vs in hs), file=out)
            print("|".join(",".join(map(nums,graphs[i])) for i in ids), file=out)
    print(f"p={p} jobs={len(rows)} branches={sum(r[1] for r in rows)}")


if __name__ == "__main__":
    main()
