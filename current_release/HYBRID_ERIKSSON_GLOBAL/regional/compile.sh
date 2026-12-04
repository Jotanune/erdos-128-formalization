#!/bin/bash
set -eu
export OMP_NUM_THREADS=3 OPENBLAS_NUM_THREADS=3 MKL_NUM_THREADS=3
name=${1:-CutMoments}
case "$name" in CutMoments|ResidualDichotomy|Variation) ;; *) exit 2 ;; esac
cd /mnt/d/Proyectos/Mates/Erdos128/HYBRID_ERIKSSON_GLOBAL/regional
repo=/mnt/d/Proyectos/Mates/Erdos128
mkdir -p tmp ro
mount --no-mtab -t squashfs -o loop,ro "$repo/agent_spectral_martingale/r3_cache/r3_library.sqfs" ro
export LEAN_PATH="$PWD/ro:$PWD:$repo/arxiv_suite_v2/lean_suite" TMPDIR="$PWD/tmp"
export LEAN_SYSROOT="$repo/nexus_bound/.toolchains/lean-4.21.0-linux"
export LD_LIBRARY_PATH="$LEAN_SYSROOT/lib/lean"
timeout 57 "$LEAN_SYSROOT/bin/lean" -j 1 -DwarningAsError=true -o "$name.olean" "$name.lean"
