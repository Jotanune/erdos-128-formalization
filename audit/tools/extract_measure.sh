#!/bin/bash
set -eu
export OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 RAYON_NUM_THREADS=1
suite="$(pwd -P)"
repo="$(dirname "$suite")"
export TMPDIR="$suite/lean_suite/.tmp"
mount --no-mtab -t squashfs -o loop,ro "$repo/agent_spectral_martingale/r3_cache/r3_library.sqfs" "$suite/lean_suite/.library"
exec /usr/bin/python3 -B tools/extract_measure.py

