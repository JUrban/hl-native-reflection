#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../build"
export OCAMLPATH=$PWD/local CAML_LD_LIBRARY_PATH=$PWD/local/zarith
export HOLLIGHT_DIR=$PWD/native-hol HOLLIGHT_USE_MODULE=0 HOLLIGHT_DEBUG_INFO=1
if [[ ${NC_FLEET:-0} == 1 ]]; then export HOLLIGHT_DIR=$PWD/fleet-hol; fi
if [[ ${NC_STOCK:-0} == 1 ]]; then export HOLLIGHT_DIR=$PWD/hol-light; fi
if [[ ${NC_BOOTSTRAP:-0} == 1 ]]; then export HOLLIGHT_DIR=$PWD/bootstrap-hol; fi
cd s2n-bignum
exec "$HOLLIGHT_DIR/ocaml-hol" -init "$HOLLIGHT_DIR/hol.ml" -I "$HOLLIGHT_DIR"
