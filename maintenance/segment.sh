#!/bin/bash
# Manual jobs use only artifacts from the immediately preceding job in this run.
set -euo pipefail
: "${RUNNER_TEMP:?}"
[[ $1 =~ ^[1-5]$ ]]
d="$RUNNER_TEMP"
out="$d/objects"
mkdir -p "$out"
if test -f "$out/complete"; then
  test "$(cat "$out/complete")" = "$GITHUB_SHA"
  exit 0
fi
curl -fsSL --retry 4 https://github.com/Jotanune/erdos-128-formalization/releases/download/v1.0.0/erdos128-reproduction-support.tar.gz -o "$d/support.tar.gz"
python -I -S -B tools/install_support.py "$d/support.tar.gz"
rm -- "$d/support.tar.gz"
# Extract authenticated layers in order without privileged mounts.
if ! command -v unsquashfs >/dev/null; then
  (cd "$d" && apt-get download squashfs-tools && dpkg-deb -x squashfs-tools_*.deb unpack)
  export PATH="$d/unpack/usr/bin:$PATH"
fi
for img in runtime/cache/{base,measure,separability,graph}.sqfs v2/formal/support/extensions.sqfs; do
  unsquashfs -processors 1 -no-progress -f -d "$d/mathlib" "$img"
done
export LEAN_SYSROOT="$PWD/runtime/toolchain" MATHLIB_PATH="$d/mathlib"
export LD_LIBRARY_PATH="$LEAN_SYSROOT/lib/lean" LEAN_EXE="$LEAN_SYSROOT/bin/lean"
# Check upstream bytes as in mounted mode before invoking the local-library driver.
python -I -S -B -c "import runpy,pathlib; runpy.run_path('v2/tools/rebuild.py')['runtime'](pathlib.Path('runtime'))"
driver=(python -I -S -B v2/tools/rebuild.py --local-libraries --out "$out")
for batch in 1 2 3 4 5; do
  if "${driver[@]}"; then
    "${driver[@]}" --audit
    printf '%s\n' "$GITHUB_SHA" > "$out/complete"
    exit 0
  else
    status=$?
    [[ $status == 75 ]] || exit "$status"
  fi
done
if [[ $1 == 5 ]]; then echo 'Final audit not reached' >&2; exit 1; fi
echo 'Checkpoint only. Proof incomplete.'
