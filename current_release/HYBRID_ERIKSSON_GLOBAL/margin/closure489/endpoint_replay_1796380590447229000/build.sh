#!/bin/bash
set -eu
export OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
ulimit -c 0
mkdir ro tmp
repo='/mnt/d/Proyectos/Mates/Erdos128'
mount --no-mtab -t squashfs -o loop,ro "$repo/agent_spectral_martingale/r3_cache/r3_library.sqfs" ro
export LEAN_PATH="$PWD:$PWD/ro:$repo/arxiv_suite_v2/lean_suite:$repo/arxiv_suite_v2/build/scientific-freeze/verified-extraction-15340/replay-work-final-lean/objects"
export TMPDIR="$PWD/tmp" LEAN_SYSROOT="$repo/nexus_bound/.toolchains/lean-4.21.0-linux"
export LD_LIBRARY_PATH="$LEAN_SYSROOT/lib/lean"
"$LEAN_SYSROOT/bin/lean" --version > version.txt
for mod in TwoRootCut CheapMomentStability CheapPhysicalMoment CheapArithmetic RootMean RootConcentration RootGeometry RootTrace RootBias RootPurchase RootAdjacencyTrace RootCross RootInteriors RootCutIdentity PhysicalCheapSites CheapEndpoint GlobalDensityBridge PrintedBCL CheapPrintedBridge; do
  a=$(date +%s%N)
  timeout -k 1 57 "$LEAN_SYSROOT/bin/lean" -j 1 -DwarningAsError=true -o "$mod.olean" "$mod.lean" > "$mod.log" 2>&1
  b=$(date +%s%N); echo "$mod $((b-a))" >> timings.txt
done
