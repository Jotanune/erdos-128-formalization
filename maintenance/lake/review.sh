#!/bin/bash
set -euo pipefail
export OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 LEAN_NUM_THREADS=1
cd "$(dirname "$0")"
: "${OBJECTS:?set OBJECTS to audited main obj directory}"
: "${MATHLIB_PATH:?set MATHLIB_PATH to pinned Mathlib library directories}"
test -f "$OBJECTS/Bound23/Final.olean"
lake --version | grep '4.21.0'
export LEAN_PATH="$OBJECTS:$MATHLIB_PATH"
timeout 60 lake env lean -j 1 -s65536 Review.lean
