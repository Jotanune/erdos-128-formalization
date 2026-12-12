# Sparse halves at the one-third degree threshold

Javier Núñez Gallego-Albertos

This is the proof companion to *Sparse halves at the one-third degree threshold and a mean deficit condition* and its Spanish edition *Mitades dispersas en la frontera del tercio y una condición de déficit medio de grado*. The manuscript contains a mathematical proof of the two graphon theorems. **The Lean proofs cover substantial parts of the argument. Neither of the two full graphon theorems is claimed as a Lean theorem here.**

Each undirected edge contributes once. The graphon convention is one half of the ordered double integral. Write \(\Delta_-=\int(1/3-d_W)_+\). The results in the paper require either a degree floor of \(1/3\), or sufficiently small \(\Delta_-\). Equality is classified only for the degree floor. There is no numerical deficit radius and no assertion of the sparse-half conjecture for all triangle-free graphs.

## Read the results

The [scope and dependency report](verification/SCOPE.md) distinguishes theorem statements, hypotheses of published origin, finite enumeration and the remaining written arguments. The terminal Lean source [ThirdLedger](src/ThirdLedger.lean) asks Lean for principal types and the axioms used transitively. The literal outputs are in [axioms.txt](verification/axioms.txt). The proof modules in `src/` are accompanied by the exact earlier sources they import in `upstream/`. The latter are included to make a source build possible without any other project archive. No copy of Lean or Mathlib is embedded here.

The stand-alone checker in `tables/` needs only the Python standard library. Run the following in the root of the extracted package, using Python 3.10 or later.

```sh
python3 -I -S -B verify.py
```

This checks the file manifest, the source closure and the finite tables. It does not execute Lean. To rebuild the Lean proofs independently, use **Lean 4.21.0** (release commit beginning `6741444a63ee`) and **Mathlib v4.21.0** (commit `308445d7985027f538e281e18df29ca16ede2ba3`) with its pinned packages. Use official release artifacts or a matching Mathlib checkout and its corresponding compiled library. Do not mix revisions.

On Unix, after extracting this archive and making those dependencies available, the following commands start a fresh build. `MATHLIB_PATH` is a colon-separated list pointing to the Mathlib and package `.olean` roots. A convenient way to obtain this list is to run `lake env printenv LEAN_PATH` from the pinned Mathlib checkout. Retain the package and Mathlib roots with absolute paths and omit any pre-existing project objects.

```sh
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export LEAN_EXE="$(command -v lean)"
"$LEAN_EXE" --version
test -n "$MATHLIB_PATH"
python3 -I -S -B verify.py --build --out ./replay
```

Use an empty output directory for an independent first pass. The builder checks source hashes, regenerates dependencies in topological order, limits each call to one Lean worker and 59 seconds, and saves each receipt before going on. Exit code 75 means the batch budget has elapsed. Repeat the last command with the same output directory to resume. Previously accepted objects are reused only when their SHA-256, source, toolchain and dependency receipt keys agree. If the external Mathlib environment changes, start again with an empty directory. Results go into `replay/receipts/`, one JSON file per module. The final target is `ThirdLedger`. The ordered source pins and imports are in `inputs.json`.

The proof modules were assembled with computational and AI assistance. The verification report is an internal reproducibility record. It does not attest to external peer review or to personal approval of every line by a third party. No additional licence is granted by this package.
