#!/bin/bash
# Reuse the completed 601-module build. The optional mounted support
# is read-only and lives for the lifetime of a private mount namespace.
set -euo pipefail
ulimit -c 0
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
here="$(cd "$(dirname "$0")" && pwd -P)"
if [ -z "${MATHLIB_PATH:-}" ] && [ -z "${ONE_THIRD_PRIVATE:-}" ]; then
  exec env ONE_THIRD_PRIVATE=yes unshare --mount --propagation private /bin/bash "$here/replay.sh" "$@"
fi
base="${THIRD_SOURCE:-$here/../third}"
root="${ERDOS_OUTPUT:-$here/../formal}"
prior="${THIRD_BUILD:-$root/one-third}"
out="${HEX_BUILD:-$root/one-third-finite}"
tmp="$out/tmp"
mkdir -p "$tmp"
export TMPDIR="$tmp" HOME="$tmp"
if [ -z "${MATHLIB_PATH:-}" ]; then
  runtime="${ERDOS_RUNTIME:-$here/../../runtime}"
  for layer in base measure separability graph; do
    mkdir -p "$tmp/$layer"
    mount --no-mtab -t squashfs -o loop,ro "$runtime/cache/$layer.sqfs" "$tmp/$layer"
  done
  mkdir -p "$tmp/merged"
  mount --no-mtab -t overlay -o "ro,lowerdir=$tmp/graph:$tmp/separability:$tmp/measure:$tmp/base" overlay "$tmp/merged"
  export LEAN_SYSROOT="$runtime/toolchain"
  export LEAN_EXE="$LEAN_SYSROOT/bin/lean"
  export LD_LIBRARY_PATH="$LEAN_SYSROOT/lib/lean"
  export MATHLIB_PATH="$tmp/merged"
fi
exec python3 -I -S -B -u "$here/verify.py" --base "$base" --base-build "$prior" --build --out "$out" "$@"
