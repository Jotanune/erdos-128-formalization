#!/bin/bash
export OMP_NUM_THREADS=3 OPENBLAS_NUM_THREADS=3 MKL_NUM_THREADS=3
set -eu
ulimit -c 0
repo=/mnt/d/Proyectos/Mates/Erdos128
here=$repo/HYBRID_ERIKSSON_GLOBAL/c2_marked
cd "$here"
mkdir -p tmp ro
mount --no-mtab -t squashfs -o loop,ro "$repo/agent_spectral_martingale/r3_cache/r3_library.sqfs" ro
export LEAN_PATH="$here/ro:$here:$repo/HYBRID_ERIKSSON_GLOBAL/margin/closure489:$repo/HYBRID_ERIKSSON_GLOBAL/c2_global/finite_lift:$repo/HYBRID_ERIKSSON_GLOBAL/audit:$repo/HYBRID_ERIKSSON_GLOBAL/c2_physical:$repo/arxiv_suite_v2/lean_suite:$repo/arxiv_suite_v2/build/scientific-freeze/verified-extraction-15340/replay-work-final-lean/objects" TMPDIR="$here/tmp"
export LEAN_SYSROOT="$repo/nexus_bound/.toolchains/lean-4.21.0-linux"
export LD_LIBRARY_PATH="$LEAN_SYSROOT/lib/lean"
for mod in "$@"; do
  timeout 57 "$LEAN_SYSROOT/bin/lean" -j 1 -DwarningAsError=true -o "$mod.olean" "$mod.lean" > "$mod.log" 2>&1 || exit $?
done

