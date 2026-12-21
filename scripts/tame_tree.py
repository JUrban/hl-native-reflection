#!/usr/bin/env python3
"""Untrusted scheduling data. One little-endian child count per machine-7 pop.
65535 marks a final graph requiring a hint. Verified calls must check their
own nodes, success flags and the completeness of any split."""
import argparse
from pathlib import Path
import subprocess as sp
from tame_bench import build, work, pin

pops = [322945, 135774924, 1349200701, 563760178]
finals = [501, 29318, 302410, 29740]


def compile_tree():
    work.mkdir(exist_ok=True)
    s = sp.check_output(["git", "show", f"{pin}:tame-candle/ref/sp_enum7.c"],
                        cwd=build/"fly", text=True)
    changes = [
        ("int p = atoi(argv[1]);", """int p = atoi(argv[1]);
  FILE *tree = fopen(argv[4],"wb");
  if (!tree) die("tree file");"""),
        ("if (g.dead) continue;", """if (g.dead == 3) { putc(0,tree); putc(0,tree); }
    if (g.dead) continue;"""),
        ("finals++; finals_g = finals;", "finals++; finals_g = finals; putc(255,tree); putc(255,tree);"),
        ("tame0 += ns;", "tame0 += ns; unsigned degree = 0;"),
        ("stack[sp++] = succ[i];", """if (!succ[i].dead || succ[i].dead == 3) degree++;
      stack[sp++] = succ[i];"""),
        ("if (limit && visited", """putc(degree & 255,tree); putc(degree >> 8,tree);
    if (limit && visited"""),
        ('printf("certifying:', 'if (ferror(tree) || fclose(tree)) die("write");\n  printf("certifying:')]
    for old, new in changes:
        assert s.count(old) == 1
        s = s.replace(old, new)
    (work/"tree.c").write_text(s)
    sp.run(["gcc", "-O3", "tree.c", "-o", "tree"], check=True, cwd=work)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cases", type=int, nargs="+", choices=range(4))
    args = parser.parse_args()
    compile_tree()
    for p in args.cases:
        path = work / f"p{p}.tree"
        log = path.with_suffix(".log")
        with log.open("w") as out:
            sp.run([work/"tree", str(p), "-", "0", path], stdout=out, check=True)
        assert path.stat().st_size == 2*pops[p]
        assert f" final_visits={finals[p]} " in log.read_text()
        print(p, path.stat().st_size, flush=True)


if __name__ == "__main__":
    main()
