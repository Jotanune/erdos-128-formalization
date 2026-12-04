#!/bin/bash
set -eu
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1
ulimit -c 0
repo=/mnt/d/Proyectos/Mates/Erdos128
here=$(pwd -P)
mkdir -p tmp ro math
mount --no-mtab -t squashfs -o loop,ro "$repo/agent_spectral_martingale/r3_cache/r3_library.sqfs" ro
mount --no-mtab --bind /home/jnune/arxiv_suite_v2_measure_4_21_0/extracted/.lake/build/lib/lean math
mount --no-mtab -o remount,bind,ro math
export LEAN_PATH="$here/math:$here/ro:$here:$repo/arxiv_suite_v2/lean_suite:$repo/arxiv_suite_v2/build/scientific-freeze/verified-extraction-15340/replay-work-final-lean/objects" TMPDIR="$here/tmp"
export LEAN_SYSROOT="$repo/nexus_bound/.toolchains/lean-4.21.0-linux"
export LD_LIBRARY_PATH="$LEAN_SYSROOT/lib/lean"
exec "$LEAN_SYSROOT/bin/lean" -j 1 -DwarningAsError=true -o "$1.olean" "$1.lean"

