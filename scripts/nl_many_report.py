#!/usr/bin/env python3
"""Check the order, goals' input inventory and timing rows of the batch test."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import statistics
from nl_many import build, groups, job


def report(path):
    selected = groups()
    logs = (line.lstrip("# ").split() for line in path.read_text(errors="replace").splitlines()
            if line.lstrip("# ").startswith("NC_MANY"))
    result = {}
    for group,rows in selected.items():
        raw = "".join(job(r) for r in rows).encode()
        assert raw == (build/f"many-{group}.tsv").read_bytes()
        inputs = []
        for r in rows:
            tag,g,i,n,t = next(logs)
            assert (tag,g,i) == ("NC_MANY_INPUT",group,r["record"])
            leaves = int(r["leaves"])
            assert int(n) == leaves*2-1 and float(t) >= 0
            inputs.append(dict(record=int(i), leaves=leaves, source_s=float(t),
                               candle_s=float(r["candle_seconds"])))
        source = sum(i["source_s"] for i in inputs)
        pairs = []
        for pair in range(4):
            times = {}
            for expected in ([8,1] if pair%2 == 0 else [1,8]):
                tag,g,i,k,m,prep,t = next(logs)
                assert (tag,g,int(i),int(k)) == ("NC_MANY",group,pair,expected)
                assert int(m) > 0 and min(float(prep),float(t)) > 0
                times[k] = dict(words=int(m),prepare_s=float(prep),apply_s=float(t))
            def total(k):
                return times[k]["prepare_s"] + times[k]["apply_s"]
            pairs.append(dict(times=times, ratio=total("1")/total("8"),
                              with_source_ratio=(source+total("1"))/(source+total("8"))))
        assert next(logs) == ["NC_MANY_REFUSED",group]
        result[group] = dict(records=inputs, tsv_sha256=sha256(raw).hexdigest(),
                             pairs=pairs, median_ratio=statistics.median(r["ratio"] for r in pairs),
                             with_source_median=statistics.median(r["with_source_ratio"] for r in pairs))
    assert next(logs) == ["NC_MANY_OK"] and next(logs,None) is None
    return dict(vm_sha256=sha256((build/"vm.bin").read_bytes()).hexdigest(),groups=result)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("log",type=Path)
    print(json.dumps(report(parser.parse_args().log),indent=2))
