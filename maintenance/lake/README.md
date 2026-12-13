# Inspect the actual final theorem with Lake

This package imports [Bound23.Final](../../v2/formal/src/Bound23/Final.lean) with the published definitions and proofs. It is an inspection target. Building the target alone does not replay the proof dependencies.

Use Linux, Python 3.12 and the full official Lean distribution (including Lake) selected by lean-toolchain. The reduced archival runtime has no Lake executable. First [restore the inputs and build the main proof](../../REPRODUCING.md) including its audit. Set OBJECTS to its absolute obj directory. Supply the same upstream libraries as the build, Mathlib commit 308445d7985027f538e281e18df29ca16ede2ba3 and the [pinned packages](../../runtime/lake-manifest.json). The local Lake manifest contains no downloaded dependencies. No automatic Lake update or newer Mathlib checkout is required.

For example, with the verified runtime already installed, prepare an ordinary user-writable directory outside the sources. The following alternative to the original mount namespace requires squashfs-tools. The extraction order implements the lower layers first. Keep support files and their licences intact.

~~~bash
set -eu
export OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 LEAN_NUM_THREADS=1
export OBJECTS="$(realpath ../lean-output/obj)"
libs="$(mktemp -d)"
for img in runtime/cache/{base,measure,separability,graph}.sqfs v2/formal/support/extensions.sqfs; do
  unsquashfs -processors 1 -no-progress -f -d "$libs" "$img"
done
export MATHLIB_PATH="$libs:$PWD/runtime/toolchain/lib/lean"
cd maintenance/lake
python3 -I -S -B prepare.py
timeout 60 lake build Review
~~~

Open this folder in the Lean editor with the environment above. Keep the libraries available as long as the editor uses the links. Use a fresh checkout for a different object set. The preparation step checks the complete main object list and all 3,306 hashes against the reference. It indexes files using symlinks, including private and server data. It does not authenticate arbitrary upstream paths. For a fresh terminal check without a Lake build cache, use `bash review.sh` before indexing. To re-elaborate the final source itself from here, in a fresh directory with the two environment variables set, use

~~~bash
LEAN_PATH="$OBJECTS:$MATHLIB_PATH" timeout 60 lake env lean -j 1 -s65536 \
  --root=../../v2/formal/src -o Final.olean ../../v2/formal/src/Bound23/Final.lean
sha256sum Final.olean
~~~

The reference digest is 4a07076f1f762d55ed3e16f51209dbb6917e440ab605384a3c7e9497831d88d1. The Lake test used the original read-only overlay and the Lake binary from the official Linux 4.21.0 archive. A separate unprivileged unsquashfs test rebuilt the same final object. Read the [measured results](../../REPRODUCTION_REPORT.md).
