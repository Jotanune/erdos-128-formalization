#!/bin/bash
set -eu
ulimit -c 0
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
here="$(pwd -P)"
suite="$(cd ../.. && pwd -P)/lean_suite"
repo="$(cd ../../.. && pwd -P)"
mkdir -p tmp ro/base ro/measure ro/separable ro/graph ro/merged
mount --no-mtab -t squashfs -o loop,ro "$repo/agent_spectral_martingale/r3_cache/r3_library.sqfs" ro/base
mount --no-mtab -t squashfs -o loop,ro ../measure_env/measure_library.sqfs ro/measure
mount --no-mtab -t squashfs -o loop,ro ../measure_separability/supplement.sqfs ro/separable
mount --no-mtab -t squashfs -o loop,ro ../graph_objects/supplement.sqfs ro/graph
mount --no-mtab -t overlay -o "ro,lowerdir=$here/ro/graph:$here/ro/separable:$here/ro/measure:$here/ro/base" overlay ro/merged
export LEAN_PATH="$here/ro/merged:$suite:$here:$repo/agent_spectral_martingale/lean"
export TMPDIR="$here/tmp"
export LEAN_SYSROOT="$repo/nexus_bound/.toolchains/lean-4.21.0-linux"
export PATH="$LEAN_SYSROOT/bin:$PATH"
export LD_LIBRARY_PATH="$here:$repo/nexus_bound/.toolchains/lean-4.21.0-linux/lib/lean"
ulimit -s 65536
exec /usr/bin/setpriv --reuid=1001 --regid=1002 --clear-groups "$repo/nexus_bound/.toolchains/lean-4.21.0-linux/bin/lean" -j 1 "$@"
