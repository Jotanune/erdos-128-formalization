> Publication update: the GitHub repository is now **public**. Earlier snapshot statements about a private repository describe the historical access state. Zenodo files remain restricted. [Lean sign-checking kit](lean_bound_477_20000/README.md) · [credits](ACKNOWLEDGMENTS.md).

# Reproducing the current update (v1.1.0)

Run `python3 current_release/tools/verify_current_bound.py --report current-check.json` with OMP/OPENBLAS/MKL threads set to 1. This authenticates the frozen 477/20000 instance and checks exact table signs and the exhaustive closed cover. See [the update guide](current_release/README.md) for the distinction between archived physical-family replay, new table checks and incomplete full Lean semantics. The new package SHA-256 is e991541ad0c5a9fb0d8cf1c243d8b8ef4cfd1237117e8968ba4de908c749d3cf. It contains no dependency cache and no solver is needed by its release checker.

For a fresh build of all 33 sign modules and their conjunction, follow the [Lean 4.21.0 sign-checking instructions](lean_bound_477_20000/README.md). The initial local attempt timed out; the later sign-only build completed successfully, as shown in the [fresh compilation receipts](lean_bound_477_20000/verification/fresh-compilation.json). This verifies the 13,530 certificate signs, not the full graph-to-row formalization or a fresh reconstruction of every physical coefficient.

The instructions below refer specifically to the earlier fully formalized v1.0.0 suite. Checking that suite does not complete the new 477/20000 physical bridge.

# Reproducing the scientific release

The repository preserves the relative paths of the final scientific capsule. Original mathematical sources, certificates, paper files and compilation receipts are byte-identical. Publication documentation and the selective distribution verifier are new; they do not replace the original mathematical verifiers.

## 1. Obtain and check the sources

The repository is public. On Linux, macOS or Windows with Git and Python 3.11 or newer:

```sh
git clone https://github.com/Jotanune/erdos-128-formalization.git
cd erdos-128-formalization
git checkout v1.0.0
python3 tools/verify_publication.py
```

The last command checks the distributed source hashes against both the publication manifest and the unchanged scientific inventory. It checks all 2,537 research source/receipt pairs, the recorded compilation and axiom evidence, eight PDFs, four submission archives and the finite control annex. It **does not** re-elaborate Lean proofs or replace that step with a hash check.

## 2. Obtain the single pinned reproduction support archive

The support contains comparison `.olean` objects, pinned Lean/Mathlib dependency layers, the exact typesetting environment and independent reconstruction metadata. No temporary research workspaces are included. These files are excluded from Git history.

```sh
gh release download v1.0.0 --repo Jotanune/erdos-128-formalization --pattern erdos128-reproduction-support.tar.gz
python3 tools/install_support.py erdos128-reproduction-support.tar.gz
python3 tools/verify_publication.py --with-support
```

The installer authenticates the archive before extraction, restricts every path to the recorded support inventory, rejects links and refuses to overwrite different bytes. It restores the original executable modes. The full scientific capsule is not required for the three mathematical/documentary reconstruction actions below. Its private historical catalogue is intentionally not in this GitHub distribution.

## 3. Fresh Lean reconstruction

Use **Linux x86_64**, including WSL2. Requirements: Python 3.11+, `squashfs-tools`, and Ubuntu GCC **13.3.0-6ubuntu2~24.04.1** for bit-identical native relinking. With another GCC, `--archived-native` explicitly selects the pinned native libraries and changes that part of the trust/reproduction path. The default unprivileged mode needs no mount permission. Allow several GB of disk space for unpacked dependencies and fresh proof objects.

```sh
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
python3 tools/portable_lean_replay.py lean --work replay-work-independent
```

This is the original reconstruction program. It topologically elaborates all research sources, with `-j 1` and a 60-second timeout per module, using pinned dependency caches and newly rebuilt research imports. The released research `.olean` files are **comparison targets only**. Native finite-check owners are re-emitted and relinked from their Lean sources. It compares rebuilt objects and literal axiom output with the original receipts and writes resumable per-module journals. Successful previous jobs are reused only after their source/runtime/import closure is rechecked. To begin with one theorem module and all its imports:

```sh
python3 tools/portable_lean_replay.py lean Main_ForestArchiveEntire --work replay-work-first
```

If the example name changes in a future release, obtain the exact theorem-module names from `SCIENTIFIC_MANIFEST.json` under `modules`; all module names in v1.0.0 are fixed. To request a genuinely cold full run, choose a new `replay-work-*` directory. Do not copy reference objects into its import directory.

Lean is **4.21.0**, compiler commit **6741444a63ee**. Mathlib is **308445d7985027f538e281e18df29ca16ede2ba3**; all subsidiary revisions are in `runtime/lake-manifest.json` and the scientific inventory. No newer compiler or Mathlib objects are substituted. Dependency sources can be independently obtained from their official repositories at those commits; a normal Lake cache download must use exactly that revision. The supplied support avoids downloads and Mathlib recompilation, and contains only one copy of each pinned layer.

## 4. Exact regional replay

```sh
python3 tools/portable_lean_replay.py regional --work replay-work-regional
```

This re-executes the five original rational auditors from their original relative source layout, checks all 118 pinned inputs and compares the recorded mathematical output (excluding elapsed time). It does not launch a solver or initiate a search. The 17 coloured duals, exact feature/Gram data, original box inclusions and their generated Lean instances are retained under `primary/repo/`, `audit/build/` and `proofs/suite/`.

## 5. Rebuild all eight papers and four arXiv submissions

```sh
python3 tools/portable_lean_replay.py papers --work replay-work-typesetting
```

This uses the pinned TeX distribution from support. It runs PDFLaTeX, BibTeX and the necessary further PDFLaTeX passes from fresh directories, checks bibliographies, references, numbering and overfull boxes, and compares all eight PDF bytes. Each English `arxiv_*_en_source.tar.gz` is separately extracted and compiled from its `.bbl`, without a `.bib` or local supplementary files.

The archived producer PDF-text checks use Python 3.12.14 and pypdf 6.10.0; a different PDF extractor can change historical text hashes without changing the PDF.

For ordinary reading or typesetting, a local TeX installation can instead compile each released `.tex` with its adjacent `.bbl` and figures. Byte-identical PDF reproduction requires the supplied pinned environment.

## Original strict gate and historical catalogue

The original producer command was `python verify_suite.py --check-report --require-complete`. Its exact verifier, formal manifest, strict receipt and log are retained under `audit/`, bound by `SCIENTIFIC_MANIFEST.json`. That producer command also interrogates a private historical document catalogue and local research-checkout locations; it is **not the standalone GitHub entry point**. `tools/portable_lean_replay.py check` likewise checks the entire original capsule, including those private historical files, and is reserved for that complete capsule.

The standalone GitHub entry points above explicitly check the selected distribution, reconstruct the full formal library, replay regional certificates and rebuild papers. They do not pretend that omitted private catalogue documents were redistributed. The complete original archive retains its original strict acceptance evidence. The publication verification report distinguishes those archived results from commands rerun for this GitHub delivery.
