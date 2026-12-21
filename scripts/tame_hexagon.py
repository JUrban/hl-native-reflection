#!/usr/bin/env python3
"""Account for the two invocations in the first interactive hexagon run.
The normal replay uses tame_results.py. No proof is read from this log."""
import argparse
import json
from pathlib import Path
from tame_results import schedule_data


def report(log):
    jobs, hashes = schedule_data(3)
    pending = set(range(len(jobs)))
    method = "walk"
    deferred = set()
    seen = 0
    rounds = []
    workers = []
    resumed = False
    active = False
    with log.open(errors="replace") as f:
        for line in f:
            w = line.lstrip("# ").split()
            if not w:
                continue
            tag = w[0]
            if tag == "NC_PARTS_BEGIN" and w[1] == "3":
                active = True
                workers.append(int(w[2]))
                continue
            if not active:
                continue
            if tag == "NC_PREVIOUS":
                assert list(map(int,w[1:])) == [3,len(jobs)-len(pending),len(pending)]
                resumed = True
            if tag == "NC_PART_METHOD":
                assert resumed and method is None and int(w[2]) == len(pending)
                method = w[1]
            if tag in ("NC_PART", "NC_PART_FAILED", "NC_PART_DEFER"):
                i = int(w[1])
                assert method and i in pending and int(w[2]) > 0
                pending.remove(i)
                event = dict(method=method,words=int(w[2]))
                if tag == "NC_PART_FAILED":
                    assert method == "walk" and w[3].startswith("Failure")
                else:
                    event.update(prepare_s=float(w[3]),call_s=float(w[4]))
                    assert min(event["prepare_s"],event["call_s"]) >= 0
                if tag == "NC_PART":
                    assert len(w) == 5 and "method" not in jobs[i]
                    jobs[i].update(event)
                    seen += 1
                else:
                    assert 'Failure("X86_RUN: missing result")' in line
                    jobs[i].setdefault("refusals",[]).append(event)
                    deferred.add(i)
            if tag == "NC_PART_COUNT":
                assert not pending and list(map(int,w[1:])) == [seen,len(deferred)]
                rounds.append(dict(method=method,proved=seen,refused=len(deferred)))
                pending,deferred,method,seen = deferred,set(),None,0
            if tag == "NC_PARTS_OK":
                assert list(map(int,w[1:3])) == [3,len(jobs)]
                elapsed = float(w[3])
                break
        else:
            raise ValueError("missing final hexagon theorem")
    assert [r["method"] for r in rounds] == ["walk","forest","path"]
    assert not (pending or deferred or method or seen)
    assert len(workers) == 2 and resumed and elapsed > 0
    assert all(r["call_s"] >= 0 for r in jobs)
    return dict(case=3,workers=workers,rounds=rounds,retry_and_join_s=elapsed,
                files_sha256=hashes,jobs=jobs)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("log",type=Path)
    print(json.dumps(report(parser.parse_args().log),indent=2))
