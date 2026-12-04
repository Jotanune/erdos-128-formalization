#!/bin/bash
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
set -eu
project=/mnt/d/Proyectos/Mates/Erdos128/HYBRID_ERIKSSON_GLOBAL/structural
archive=/mnt/d/Proyectos/Mates/Erdos128/agent_spectral_martingale
mount --no-mtab -t squashfs -o loop,ro "$archive/r3_cache/r3_library.sqfs" "$project/mount"
export LEAN_PATH="$project/mount"
export TMPDIR="$project"
cd "$project"
exec /usr/bin/setpriv --reuid=1001 --regid=1002 --clear-groups /usr/bin/timeout -k .1 54 /mnt/d/Proyectos/Mates/Erdos128/nexus_bound/.toolchains/lean-4.21.0-linux/bin/lean -j 1 "$@"

