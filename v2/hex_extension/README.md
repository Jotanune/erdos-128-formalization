# Finite supplement to the one-third paper

Javier Núñez Gallego-Albertos

The supplement accompanies *Sparse halves at the one-third degree threshold and a mean deficit condition* and *Mitades dispersas en la frontera del tercio y una condición de déficit medio de grado*. It extends the unmodified proof collection of 601 modules. The single entry point [ThirdAddendum.lean](src/ThirdAddendum.lean) reads back the precise interfaces and their transitive axioms.

The weighted Vega result now includes a proof of the required finite Andrásfai assertion. The finite hexagon reduction eliminates its final small-loss case. The finite result at degrees strictly greater than one third is conditional only on the stated graph classification. At the endpoint the formal reduction leaves the three-colour case. The ordered-array estimate for that case is verified, while extraction of those data from cyclic components is a written proof. See [the scope statement](verification/SCOPE.md) and [the Lean transcript](verification/ThirdAddendum.txt). The full graphon theorems remain a combination of written and formal arguments.

**Lectura en español.** Este suplemento conserva los 601 módulos anteriores y demuestra la parte de Andrásfai usada para los grafos de Vega y el último caso finito del hexágono. La clasificación de los grafos maximales que satisfacen la condición de las listas es una premisa externa explícita en la implicación de grado estricto. Para el extremo no estricto, se reduce la posible violación al caso tricolorable y se verifica el cálculo para el cuadro ordenado de masas. Extraer ese cuadro del grafo y completar los argumentos de grafones requiere aún la demostración escrita. La sección final del artículo distingue estos pasos.

## Reproduce the checks

Use Python 3.10 or later and its standard library. The examples below assume the two directories are siblings under `v2`. The base is the proof collection containing `ThirdLedger.lean`, not the paper's TeX directory.

```sh
python3 -I -S -B v2/third/verify.py
python3 -I -S -B v2/hex_extension/verify.py --base v2/third
```

These commands check the packages, the finite tables in the base and the archived evidence. They do not execute Lean. To compile, use Lean 4.21.0, release commit beginning `6741444a63ee`, with Mathlib v4.21.0 at `308445d7985027f538e281e18df29ca16ede2ba3` and its matching packages. Set `MATHLIB_PATH` to the pinned compiled library paths and `LEAN_EXE` to that release's executable. Do not mix revisions.

```sh
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export ERDOS_OUTPUT="$PWD/out"
python3 -I -S -B v2/third/verify.py --build --out "$ERDOS_OUTPUT/one-third"
python3 -I -S -B v2/hex_extension/verify.py --base v2/third \
  --base-build "$ERDOS_OUTPUT/one-third" --build \
  --out "$ERDOS_OUTPUT/one-third-finite"
```

When using the distribution's Linux runtime instead of a separately configured Mathlib, a user with private mount permissions can run the following from the distribution root. The launchers mount the supplied caches read-only. The second command reuses the first command's completed output.

```sh
export ERDOS_RUNTIME="$PWD/runtime"
export ERDOS_OUTPUT="$PWD/out"
bash v2/formal/replay.sh --third
bash v2/hex_extension/replay.sh
```

Both builds use one Lean worker, 59 seconds per module and resumable time budgets. An exit code of 75 means the batch budget was reached. Repeat that same command until it finishes successfully before proceeding. The supplement launcher accepts overrides via `THIRD_SOURCE` for the base package, `THIRD_BUILD` for its output and `HEX_BUILD` for the separate supplement output. Use local Linux storage for the two build trees.

The supplemental reader checks the base sources, all 601 receipts and actual object hashes. Each additional module is keyed by its source, compiler version, pinned Mathlib revision and direct import hashes. The reader compares the literal compiler output and object bytes against the recorded clean build. [inputs.json](inputs.json) lists modules in compilation order. [rebuild.json](verification/rebuild.json) records per-module receipts and [observations.json](verification/observations.json) maps distinct local declarations to the reported axiom sets. The 153 names include auxiliary statements. They are neither an enumeration of new mathematical theorems nor a claim of external peer review.

Computational tools and AI assistance were used in the proofs, verification code and writing. No additional licence is granted by this supplement.
