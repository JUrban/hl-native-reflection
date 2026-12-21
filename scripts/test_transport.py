"""Test the kernel's exact transport code, outside HOL. No theorems here."""
import hashlib
from pathlib import Path
import struct
import subprocess as sp
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[1]
src = (root / "kernel/run.ml.inc").read_text()
pin = (root / "kernel/pin.ml.inc").read_text()
request = struct.pack("<4s6I", b"NCR1", 7, 1, 0, 1, 0, 0) + bytes.fromhex("488b01488906c3") + b"abcdefgh"
installed = hashlib.sha256((root / "build/monitor").read_bytes()).hexdigest()
code = """
let nc_process_ok = function Unix.WEXITED 0 -> true | _ -> false
let nc_monitor = Sys.argv.(1)
let nc_monitor_hash = Sys.argv.(2)
"""
code += pin[pin.index("  let nc_digest"):pin.index("  let nc_freeze")]
code += src[src.index("  let nc_fail"):src.index("  (* HOL numeral")]
code += src[src.index("  let nc_call"):src.index("  let X86_RUN")]
code += """
let () =
  try
    let r = nc_call (really_input_string stdin 43) 8 in
    (* Independent oracle for the copy program. This comparison belongs to
       the test alone. No supplied result enters a HOL kernel. *)
    if r <> "abcdefgh" then print_endline "oracle rejected"
    else print_endline "correct"
  with Failure msg -> print_endline msg
     | End_of_file -> print_endline "short"
"""
with TemporaryDirectory() as d:
    work = Path(d)
    (work / "test.ml").write_text(code)
    sp.run(["ocamlc", "unix.cma", "test.ml", "-o", "test"], cwd=work, check=True)

    def test(name, filename, digest, expected):
        p = sp.run([work / "test", filename, digest], input=request,
                   capture_output=True, timeout=15, check=True)
        assert p.stdout.decode().strip() == expected, (name, p)
        print(name, expected)

    test("real", root / "build/monitor", installed, "correct")
    fake = work / "monitor"
    fake.write_text("""#!/usr/bin/python3
import sys
a = bytearray(sys.stdin.buffer.read())
b = a[-8:]
case = sys.argv[0].split("/")[-1]
if case == "code": a[28] ^= 1
if case == "stale": a[-1] ^= 1
if case == "wrong": b[0] ^= 1
if case == "long": b.append(0)
if case == "short": b.pop()
sys.stdout.buffer.write(a+b)
if case == "failed": sys.exit(1)
""")
    fake.chmod(0o700)
    fakedigest = hashlib.sha256(fake.read_bytes()).hexdigest()
    for case, reason in [("wrong", "oracle rejected"),
                         ("code", "X86_RUN: image or input mismatch"),
                         ("stale", "X86_RUN: image or input mismatch"),
                         ("long", "X86_RUN: trailing output"),
                         ("short", "short"),
                         ("failed", "X86_RUN: monitor failed")]:
        exe = work / case
        exe.symlink_to(fake)
        # Replacing the monitor without changing the trusted pin always fails.
        test(case, exe, installed, "X86_RUN: monitor changed")
        # Give the transport tests their own deliberately fake pin.
        test(case, exe, fakedigest, reason)
