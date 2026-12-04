#!/bin/bash
set -eu
ulimit -c 0
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
suite="$(pwd -P)"

repo="$(dirname "$(dirname "$suite")")"
mountpoint="$suite/.library"
mount --no-mtab -t squashfs -o loop,ro "$repo/agent_spectral_martingale/r3_cache/r3_library.sqfs" "$mountpoint"
# Resolve the thousands of standard imports on SquashFS before probing the Windows volume.
export LEAN_PATH="$mountpoint:$suite:$repo/agent_spectral_martingale/lean"
extra="$suite/../build/measure_env/measure_library.sqfs"
if [ -f "$extra" ] && [ -f "$suite/../build/measure_env/overlay.json" ]; then
    extended="$suite/.measure_library"
    merged="$suite/.merged_library"
    mkdir -p "$extended" "$merged"
    mount --no-mtab -t squashfs -o loop,ro "$extra" "$extended"
    layers="$extended:$mountpoint"
    supplement="$suite/../build/measure_separability"
    if test -f "$supplement/receipt.json"; then
        mkdir -p "$suite/.separable_library"
        mount --no-mtab -t squashfs -o loop,ro "$supplement/supplement.sqfs" "$suite/.separable_library"
        layers="$suite/.separable_library:$layers"
    fi
    graph_objects="$suite/../build/graph_objects"
    if test -f "$graph_objects/receipt.json"; then
        mkdir -p "$suite/.graph_library"
        mount --no-mtab -t squashfs -o loop,ro "$graph_objects/supplement.sqfs" "$suite/.graph_library"
        layers="$suite/.graph_library:$layers"
    fi
    mount --no-mtab -t overlay -o "ro,lowerdir=$layers" overlay "$merged"
    export LEAN_PATH="$merged:$suite:$repo/agent_spectral_martingale/lean"
fi
export TMPDIR="$suite/.tmp"
stack=()
case "${!#}" in
  Main_ForestArchiveUpper*.lean|Main_ForestArchiveUnion.lean|Main_ForestMask*.lean|Main_ForestArchiveEntire.lean)
    ulimit -s 65536
    stack=(-s 65536)
    ;;
esac
exec /usr/bin/setpriv --reuid=1001 --regid=1002 --clear-groups "$repo/nexus_bound/.toolchains/lean-4.21.0-linux/bin/lean" -j 1 "${stack[@]}" "$@"
