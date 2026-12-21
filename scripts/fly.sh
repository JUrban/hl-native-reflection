#!/bin/bash
# Keep the original certificates and the later V4 replacements separate.
set -euo pipefail
cd "$(dirname "$0")/../build"
checkout() {
    local dir=$1 source=$2 pin=$3
    if [[ ! -d $dir/.git ]]; then
        git init -q "$dir"
        git -C "$dir" remote add origin "https://github.com/$source"
    fi
    if ! git -C "$dir" rev-parse --verify HEAD >/dev/null 2>&1; then
        git -C "$dir" fetch --no-tags --depth=1 origin "$pin"
        git -C "$dir" checkout -q --detach FETCH_HEAD
    fi
    test "$(git -C "$dir" rev-parse HEAD)" = "$pin"
    git -C "$dir" diff --exit-code HEAD
}
checkout fly JUrban/flyspeck-candle-project bce068ce33343cd408a4947df4e43364b41bab0e
checkout flyspeck flyspeck/flyspeck 1ce0353008eba83d3c76ae9a25c3c242e4802d53
for name in certs certs-recert; do
    mkdir -p "$name"
    tar -xf "fly/nl-fleet-v4/reports/$name.tar.xz" -C "$name"
done
