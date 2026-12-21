"""Black-box tests only. A successful answer here never creates a theorem."""
import signal
import struct
import subprocess as sp
from pathlib import Path

monitor = Path(__file__).resolve().parents[1] / "build/monitor-test"
data = b"abcdefgh"


def request(code, *, m=1, n=0, p=1, k=0, status=0, payload=data):
    b = bytes.fromhex(code)
    return struct.pack("<4s6I", b"NCR1", len(b), m, n, p, k, status) + b + payload


def run(label, buf, expected=None, timeout=False):
    r = sp.run([monitor], input=buf, capture_output=True, timeout=5)
    if expected is not None:
        assert r.returncode == 0 and r.stdout == buf + expected, (label, r)
    else:
        status = -signal.SIGALRM if timeout else 1
        assert r.returncode == status and not r.stdout, (label, r)
    print("ok", label)


copy = request("488b01 488906 c3")
run("one input", copy, data)
run("two inputs", request("498b01 488906 c3", n=1, payload=data + data[::-1]), data[::-1])
run("zero lengths", request("c3", m=0, p=0, payload=b""), b"")
run("zero status", request("31c0 c3", status=1), bytes(8))
run("bad status", request("b801000000 c3", status=1))
run("truncated", copy[:-1])
run("trailing", copy + b"x")
run("bad version", b"XXXX" + copy[4:])
run("invalid flag", request("c3", status=2))
run("empty image", request(""))
run("oversized output", request("c3", p=2**20 + 1))
run("oversized stack", request("c3", k=2**26 + 1))
run("wrong breakpoint", request("cc"))
run("wrong stack", request("c20800"))
run("read-only input", request("488901 c3"))
run("guard", request("48898600100000 c3"))
run("fault", request("0f0b"))
run("system call denied", request("b827000000 0f05 c3"))
run("timeout", request("ebfe"), timeout=True)
