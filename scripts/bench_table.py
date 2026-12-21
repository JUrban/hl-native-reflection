"""Extract only complete, oracle-checked timing rows from a HOL replay."""
import csv
from pathlib import Path
from statistics import median
import sys

log = Path(sys.argv[1]).read_text(errors="replace")
assert log.count("NC_BENCH_START") == 1
body, end, _ = log.split("NC_BENCH_START")[1].partition("NC_BENCH_FINISH")
assert end and "NC_ERROR" not in body and "Exception:" not in body and "Error:" not in body
rows = {}
with Path(sys.argv[2]).open("w") as f:
    out = csv.writer(f, lineterminator="\n")
    out.writerow(["bits", "operation", "conversion", "trial", "outcome", "seconds"])
    pending = None
    for line in body.splitlines():
        if line.startswith("# "):
            line = line[2:]
        if not line.startswith("NC_"):
            continue
        tag, bits, op, kind, i, *elapsed = line.split()
        key = (int(bits), op, kind)
        if tag == "NC_BEGIN":
            assert pending is None
            pending = key, i
            continue
        assert pending == (key, i) and tag in ("NC_TIME", "NC_TIMEOUT")
        pending = None
        values = rows.setdefault(key, [])
        assert int(i) == len(values) + 1 and len(elapsed) == 1
        values.append(float(elapsed[0]) if tag == "NC_TIME" else None)
        out.writerow([*key, i, "ok" if tag == "NC_TIME" else "timeout", *elapsed])
    assert pending is None
assert len(rows) == 32
print("| Bits per input | Native add | Derived add | Native multiply | Derived multiply |")
print("| ---: | ---: | ---: | ---: | ---: |")
for bits in (64, 256, 1024, 4096, 16384, 65536, 262144, 1000000):
    cells = [f"{bits:,}"]
    for op in ("add", "mul"):
        for route in ("native", "derived"):
            vals = rows[bits, op, route]
            if None in vals:
                assert vals[-1] is None
                cells.append("30 s cutoff")
            else:
                assert len(vals) == 3
                cells.append(f"{median(vals):.4g}")
    print("|", " | ".join(cells), "|")
