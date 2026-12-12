#!/bin/bash
set -euo pipefail
ulimit -c 0
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
cd "$(dirname "$0")"
here="$(pwd -P)"
if [ -z "${ERDOS_PRIVATE_MOUNTS:-}" ] && [ -z "${MATHLIB_PATH:-}" ]; then
  exec env ERDOS_PRIVATE_MOUNTS=yes unshare --mount --propagation private /bin/bash "$here/replay.sh" "$@"
fi
runtime="${ERDOS_RUNTIME:-$here/../../runtime}"
if [ -z "${MATHLIB_PATH:-}" ]; then
  for layer in base measure separability graph; do
    mkdir -p "$here/cache/$layer"
    mount --no-mtab -t squashfs -o loop,ro "$runtime/cache/$layer.sqfs" "$here/cache/$layer"
  done
  mkdir -p "$here/cache/extensions" "$here/cache/merged"
  mount --no-mtab -t squashfs -o loop,ro "$here/support/extensions.sqfs" "$here/cache/extensions"
  mount --no-mtab -t overlay -o "ro,lowerdir=$here/cache/extensions:$here/cache/graph:$here/cache/separability:$here/cache/measure:$here/cache/base" overlay "$here/cache/merged"
  export MATHLIB_PATH="$here/cache/merged"
  export LEAN_SYSROOT="$runtime/toolchain"
  export LD_LIBRARY_PATH="$LEAN_SYSROOT/lib/lean"
  export LEAN_EXE="$LEAN_SYSROOT/bin/lean"
fi
export TMPDIR="$here/tmp" HOME="$here/tmp" PYTHONDONTWRITEBYTECODE=1
mkdir -p tmp receipts obj
if [ "${1:-}" = --third ]; then
  shift
  exec python3 -I -S -B -u "${THIRD_SOURCE:-$here/../third}/verify.py" --build --out "${ERDOS_OUTPUT:-$here}/one-third" --budget 2250 "$@"
fi
if [ "${1:-}" = --third-audit ]; then
  shift
  exec python3 -I -S -B -u tools/audit_third.py "${THIRD_SOURCE:-$here/../third}" "${THIRD_BUILD:-${ERDOS_OUTPUT:-$here}/one-third}" "${ERDOS_OUTPUT:-$here}/one-third-audit" "$@"
fi
if [ "${1:-}" = --audit ]; then
  shift
  exec python3 -I -S -B -u tools/audit_closure.py "$@"
fi
exec python3 -B -u build.py "$@"
