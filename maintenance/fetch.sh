#!/bin/bash
set -euo pipefail
: "${RUNNER_TEMP:?choose an empty temporary directory}"
assets="$RUNNER_TEMP/assets"
mkdir -p "$assets"
for name in erdos128-v2-data.tar.gz erdos128-v2-exact.zip erdos128-v2-records.tar.gz; do
  curl -fsSL --retry 4 "https://github.com/Jotanune/erdos-128-formalization/releases/download/v2.0.0/$name" -o "$assets/$name"
done
python -I -S -B v2/tools/verify.py --install "$assets"
