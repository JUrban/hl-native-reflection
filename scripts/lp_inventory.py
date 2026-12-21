#!/usr/bin/env python3
"""Inspect only the pinned Flyspeck Git objects. This is a structural survey."""
from hashlib import sha256
import io
from pathlib import Path
import subprocess as sp
import tarfile

root = Path(__file__).resolve().parents[1]
build = root / "build"
rev = "1ce0353008eba83d3c76ae9a25c3c242e4802d53"


def blob(name):
    return sp.check_output(["git", "--no-replace-objects", "-C", build / "flyspeck",
                            "cat-file", "blob", f"{rev}:formal_lp/{name}"])


def main():
    types = blob("hypermap/main/lp_certificate.hl").split(b"type lp_certificate_info =")[0]
    src = build / "lp_scan.ml"
    exe = build / "lp_scan"
    src.write_bytes(types + (root / "scripts/lp_inventory.ml").read_bytes())
    sp.run(["ocamlopt", "-o", exe, src], check=True)
    print("\t".join("shard bytes sha256 roots splits leaves infeasible depth weights "
                    "max_per_leaf min_weight max_weight precision_counts split_counts".split()))
    for kind, count in (("easy", 24), ("hard", 15)):
        for i in range(1, count+1):
            name = f"{kind}_{i}"
            if name == "hard_7":
                buf = blob(f"glpk/binary/{name}.tar.gz")
                with tarfile.open(fileobj=io.BytesIO(buf), mode="r:gz") as archive:
                    file, = archive.getmembers()
                    if file.name != "hard_7.dat" or not file.isfile():
                        raise ValueError(file.name)
                    buf = archive.extractfile(file).read()
            else:
                buf = blob(f"glpk/binary/{name}.dat")
            info = sp.check_output([exe], input=buf).decode().rstrip("\n")
            print(name, len(buf), sha256(buf).hexdigest(), info, sep="\t")


if __name__ == "__main__":
    main()
