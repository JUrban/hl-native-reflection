#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build
cd build
checkout() {
    local dir=$1 source=https://github.com/$2 pin=$3
    if [[ -n ${NC_CACHE:-} && -d ${NC_CACHE:-}/$dir/.git ]]; then
        source=$NC_CACHE/$dir
    fi
    if [[ ! -d $dir/.git ]]; then git init -q "$dir"; fi
    if ! git -C "$dir" rev-parse --verify HEAD >/dev/null 2>&1; then
        git -C "$dir" fetch --no-tags --depth=1 "$source" "$pin"
        git -C "$dir" checkout -q --detach FETCH_HEAD
    fi
    test "$(git -C "$dir" rev-parse HEAD)" = "$pin"
    git -C "$dir" diff --exit-code HEAD
}
checkout hol-light jrh13/hol-light 18bf208633d206f69a63d7691630ed5ade0626fb
checkout s2n-bignum awslabs/s2n-bignum 662afc22c16f59e8c75d58b126958dc07be496a3
checkout Zarith ocaml/Zarith 667d742948914aa1f80d5ad5abb98bc412335e51
mkdir -p local/zarith
(cd Zarith && ./configure && make -j4)
cp Zarith/{META,*.cmi,*.cma,*.cmx,*.cmxa,*.a,*.so} local/zarith/
export OCAMLPATH=$PWD/local CAML_LD_LIBRARY_PATH=$PWD/local/zarith
make -C hol-light
make -C s2n-bignum/x86 -j4 generic/bignum_{add,mul}.{o,obj}
hol-light/ocaml-hol -version
