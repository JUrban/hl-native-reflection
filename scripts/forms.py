"""Inventory the native images. Adapted from verified-holtrace/tests/forms.py."""
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys
import tempfile

def decode(code, base=0):
    with tempfile.NamedTemporaryFile() as f:
        f.write(code)
        f.flush()
        out = subprocess.check_output(["objdump", "-Dw", "-b", "binary", "-mi386:x86-64",
                                       "-Mintel", f.name], text=True)
    pos = 0
    for line in out.splitlines():
        if "\t" not in line:
            continue
        off, data, insn = line.split("\t")
        raw = bytes.fromhex(data)
        if int(off.strip()[:-1], 16) != pos or not raw or code[pos:pos+len(raw)] != raw:
            raise ValueError(line)
        yield pos + base, raw, " ".join(insn.split("#")[0].split())
        pos += len(raw)
    if pos != len(code):
        raise ValueError("incomplete disassembly")


def form(raw, insn):
    op, _, operands = insn.partition(" ")
    if op.startswith("j") or op == "call":
        return op + (" rel8" if len(raw) == 2 else " rel32")
    if op in ("ret", "nop", "endbr64"):
        return op
    kinds = []
    code = raw[1:] if 0x40 <= raw[0] <= 0x4f else raw
    for arg in operands.split(","):
        if arg.startswith("0x"):
            if raw[0] == 0x66:
                kind = "i16"
            elif op == "movabs":
                kind = "i64"
            elif op in ("bt", "bts", "shl", "shr", "shrd") or code[0] in (0x2c, 0x3c, 0x80, 0x83, 0x6b, 0xc6):
                kind = "i8"
            else:
                kind = "i32"
        elif arg.startswith("["):
            kind = "rip" if "rip" in arg else "addr"
        elif " PTR " in arg:
            kind = {"BYTE": "m8", "WORD": "m16", "DWORD": "m32", "QWORD": "m64"}[arg.split()[0]]
        elif arg.startswith("xmm"):
            kind = "xmm"
        elif arg.startswith("e") or arg.endswith("d"):
            kind = "r32"
        elif arg.startswith("r") and not arg.endswith("b"):
            kind = "r64"
        elif re.fullmatch("r[0-9]+b|[abcd]l|[sd]il", arg):
            kind = "cl" if op in ("shl", "shr") else "r8"
        elif arg == "1":
            kind = "1"
        else:
            raise ValueError(insn)
        kinds.append(kind)
    return op + " " + ",".join(kinds)


def assemble(text):
    with tempfile.TemporaryDirectory() as d:
        obj, blob = Path(d)/"one.o", Path(d)/"one.bin"
        subprocess.run(["as", "--64", "-o", obj], check=True, text=True,
                       input=".intel_syntax noprefix\n" + text + "\n")
        subprocess.run(["objcopy", "-O", "binary", "-j", ".text", obj, blob], check=True)
        (_, raw, insn), = decode(blob.read_bytes())
        return raw, insn


def samples(key, rows):
    if " rel" in key or key in ("ret", "lea r64,rip", "push r64", "pop r64"):
        return []
    chosen = {}
    for _, raw, insn in rows:
        mode = "reg"
        if " PTR " in insn:
            mode = "mem"
            insn = re.sub(r"\[.*\]", "[rsp+32]", insn)
        if re.search(r"\b(rsp|rip|esp|spl)\b", insn.replace("[rsp+32]", "")):
            continue
        if mode == "mem":
            raw, insn = assemble(insn)
        if form(raw, insn) != key:
            continue
        chosen[raw] = mode
        if key.split()[0] not in ("bt", "bts"):
            break
    if not chosen:
        raise ValueError("no safe example for " + key)
    return [(v, k) for k, v in chosen.items()]


groups = defaultdict(list)
pool = {"reg": [], "mem": []}
print("# Native instruction forms")
print()
print("Counts include each instruction once per program. The tests sample each")
print("form with a safe address for memory operands. Branches, PUSH, POP and")
print("RET use the upstream branch, stack and call harnesses. The external")
print("INT3 observation is covered separately in [the proof](../proof/observe.ml).")
print()
print("| Program | Bytes | Instructions | SHA-256 |")
print("| --- | ---: | ---: | --- |")
images = {}
for line in Path("results/a1-images.txt").read_text().splitlines():
    name, data = line.split()
    images[name] = bytes.fromhex(data)
for name in ("mini", "vm"):
    images[name] = Path(f"build/{name}.bin").read_bytes()
for name, image in images.items():
    insns = list(decode(image))
    for off, raw, insn in insns:
        if insn.startswith("j"):
            target = int(insn.split()[1], 16)
            assert target in {pos for pos, _, _ in insns}
        groups[form(raw, insn)].append((off, raw, insn))
    print(f"| {name} | {len(image)} | {len(insns)} | `{sha256(image).hexdigest()}` |")
print()
print("| Form | Count | Test bytes or harness |")
print("| --- | ---: | --- |")
for key, rows in sorted(groups.items()):
    cases = samples(key, rows)
    for mode, raw in cases:
        pool[mode].append(raw)
    how = ", ".join(raw.hex() for _, raw in cases)
    if not how:
        how = ("branch" if key.startswith("j") else "stack" if key.startswith(("push", "pop"))
               else "call")
    print(f"| `{key}` | {len(rows)} | {how} |")
if len(sys.argv) > 1:
    with Path(sys.argv[1]).open("w") as out:
        for mode, name in (("reg", "iclasses_regreg"), ("mem", "iclasses_simplemem")):
            print("let " + name + " = [", file=out)
            for raw in pool[mode]:
                print(" [" + ";".join(map(str, raw)) + "];", file=out)
            print("];;", file=out)
