#!/bin/bash
set -eu
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1
suite="$(pwd -P)"
repo="$(dirname "$suite")"
math="$repo/agent_spectral_martingale/r3_mathlib"
mountpoint="$suite/lean_suite/.library"
mount --no-mtab -t squashfs -o loop,ro "$repo/agent_spectral_martingale/r3_cache/r3_library.sqfs" "$mountpoint"
export LEAN_PATH="$mountpoint:$math"
export LEAN_SRC_PATH="$math"
export MATHLIB_CACHE_DIR="$suite/build/measure_env"
export TMPDIR="$suite/lean_suite/.tmp"
exec /usr/bin/setpriv --reuid=1001 --regid=1002 --clear-groups "$repo/nexus_bound/.toolchains/lean-4.21.0-linux/bin/lean" -j 1 --run "$suite/tools/measure_hash.lean" "$@"

