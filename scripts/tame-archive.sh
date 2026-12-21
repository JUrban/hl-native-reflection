#!/bin/bash
# Follow the original OCaml selection of graphs, independently of the
# planner and hint files. Build the large literal outside the HOL process.
set -euo pipefail
cd "$(dirname "$0")/../build"
mkdir -p tame
cd tame
src=../flyspeck/formal_graph/archive/archive_all.ml
echo "703ea865a124aa69f0ee12d94df7065bbbf5701a3085776e24632d14493474db  $src" | sha256sum -c
# The OCaml compiler traverses a literal with nearly 20,000 elements.
ulimit -S -s 262144
export OCAMLRUNPARAM=l=256M
ocamlc -c -o archive_data.cmo "$src"
ocamlc -c -o tame_export.cmo ../../scripts/tame_export.ml
ocamlc -o export_graphs archive_data.cmo tame_export.cmo
./export_graphs > complete.tmp
echo "00f96f478a02b2860fd3a75903c318c09ed6e8a483f8869dd0ab95a3346027e8  complete.tmp" | sha256sum -c
mv complete.tmp complete.archive
