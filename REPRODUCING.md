# Reproducing edition 2.0.0

All commands below start at the top level of the versioned source tree. They use **CPython 3.12** with assertions enabled and only the standard library. The reference build used x86-64 Linux, Lean 4.21.0, Mathlib v4.21.0 and TeX Live 2026. Fetch the files first. The proof build and the numerical checks themselves work offline. Read the [trust and scope guide](VERIFICATION.md) before interpreting a successful run.

The [asset list](DISTRIBUTION.md) distinguishes a source archive, three numerical supplements, the reusable runtime and the printable papers. A digest check, a rational replay, a Lean build and a dependency audit answer different questions.

## 1. Obtain the source tree

Use a fresh directory. On Linux, with Git and curl installed, one option is

~~~sh
set -eu
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
git clone --branch v2.0.0 --depth 1 https://github.com/Jotanune/erdos-128-formalization.git halves
cd halves
python3 -I -S -B v2/tools/verify.py
~~~

Alternatively, extract `erdos128-v2-sources.tar.gz` into an empty directory and change to that directory. It contains the files needed for this edition, including the licence texts and the runtime installer. The Git tag also preserves the older research collections. Use the same version throughout and preserve line endings.

The first check verifies the recorded source hashes, dependency keys, formal reports, article files, submission packages and the one-third finite tables. It does not compile Lean.

## 2. Restore the numerical inputs

The three files may be obtained from [Zenodo](https://doi.org/10.5281/zenodo.25121164) or the [GitHub release](https://github.com/Jotanune/erdos-128-formalization/releases/tag/v2.0.0). The following commands fetch only the files needed to extend a checkout. For an independent check compare `SHA256SUMS` with the second distribution channel.

~~~sh
mkdir -p ../assets
base=https://github.com/Jotanune/erdos-128-formalization/releases/download
for item in SHA256SUMS erdos128-v2-data.tar.gz erdos128-v2-records.tar.gz erdos128-v2-exact.zip
do
  curl -fL --retry 4 "$base/v2.0.0/$item" -o "../assets/$item"
done
(cd ../assets && sha256sum --check --ignore-missing SHA256SUMS)
python3 -I -S -B v2/tools/verify.py --install ../assets --full --crosswalk
~~~

The installer checks the length and digest of each archive, accepts only the listed regular members and refuses to replace different local contents. For later runs use `--full --crosswalk` without `--install`. The full check reads both recorded dependency graphs, walks from every principal theorem and compares their reachable axioms, compiled calls and literal reports. The graphs are extracted anew from proof objects in step 5.

The crosswalk decodes the Lean input words and compares the six exact ledgers entry by entry with the extracted physical terms. The expected report has **13,626,760** cell contributions, **5,740** summed coordinates and a positive minimum margin. [Reference output](v2/crosswalk.json)

## 3. Reproduce the rational argument

~~~sh
python3 -I -S -B v2/tools/rational.py --out ../arithmetic
~~~

The output directory must be new. The command authenticates and unpacks the inner certificate archive, runs all 31 readers and three additional checks, and verifies that the input hashes have not changed. Expect `PASS exact certificate replay for beta < 23/1000` in `../arithmetic/replay.txt`. A Python check of the integer arrays cannot by itself justify a physical inequality. The [written proof](v2/documents/bound/en/bound_en.pdf) and the [formal derivation](v2/formal/src/Bound23/Final.lean) provide that justification.

For the inverse arithmetic audit, follow [the additional instructions](v2/review/public/supplement/README.md) with the absolute path to `../arithmetic/inputs` as `ROOT`. They include a fresh export from the original readers, deletion checks, recovery of nine-position terms and deliberately invalid inputs. Use independent fresh output directories for those commands.

## 4. Install the pinned environment

The [unchanged support file](https://github.com/Jotanune/erdos-128-formalization/releases/download/v1.0.0/erdos128-reproduction-support.tar.gz) is shared with version 1.0.0. Download it once. It is not necessary to rebuild Mathlib. The installer checks the archive against the old publication manifest and restores the original file modes.

~~~sh
base=https://github.com/Jotanune/erdos-128-formalization/releases/download
curl -fL --retry 4 "$base/v1.0.0/erdos128-reproduction-support.tar.gz" \
  -o ../assets/erdos128-reproduction-support.tar.gz
python3 -I -S -B tools/install_support.py ../assets/erdos128-reproduction-support.tar.gz
~~~

The reference Lean runtime uses read-only SquashFS images and a read-only overlay. The extra objects for this edition and the exact revisions are [identified here](v2/formal/support/extensions.json). The script creates a private mount namespace. Use a disposable Linux VM with `unshare`, loop devices, SquashFS and OverlayFS available and with permission to mount in that namespace. The reference layout uses paths without spaces or colons. Review the software before running it. No network connection or package manager is required after installation.

An alternative is to supply `LEAN_EXE`, `LEAN_SYSROOT` and `MATHLIB_PATH` yourself and append `--local-libraries` to **each** build and audit command. The first is the absolute Lean binary, the second is its prefix, and the third is a colon-separated Lean search path for the same compiled upstream libraries, with no project objects. Set `LD_LIBRARY_PATH` if needed. This mode skips validation of the local distribution. Use Lean release commit `6741444a63ee` and Mathlib commit `308445d7985027f538e281e18df29ca16ede2ba3`, including the [pinned packages](runtime/lake-manifest.json). Different builds may give different object bytes. A mismatch fails the reference comparison.

## 5. Rebuild and audit both Lean projects

Choose an empty output directory outside the sources. The drivers use one Lean thread and a 59-second limit per compilation. Work is divided into batches. **Status 75** is a checkpoint. Only that status should be retried automatically. A timeout, error or disagreement needs investigation. The following shell routine preserves a failure and resumes completed batches.

~~~sh
run_proofs() {
  while :; do
    if python3 -I -S -B v2/tools/rebuild.py --out ../lean-output "$@"; then
      break
    else
      status=$?
      if [ "$status" -ne 75 ]; then return "$status"; fi
    fi
  done
}
run_proofs
run_proofs --audit
run_proofs --third
run_proofs --hex
run_proofs --third --audit
~~~

The first project contains the weighted universal theorem and formal results from seven companion papers. The paper on the one-third threshold has a separate graph. First build the 601 modules including the earlier graphon results, then the 35 modules in `hex_extension` with `--hex`. The last command audits the two sets together. Both projects write into the chosen output tree. No project `.olean` is supplied. Allow several hours for a complete serial run. The ordinary commands compare every object with the reference digest. The audit commands load these objects, traverse types and proof terms and compare names, literal axiom output and the expanded graph digest. The graphon proof boundary is detailed in [the base report](v2/third/verification/SCOPE.md) and [the supplement](v2/hex_extension/verification/SCOPE.md).

## 6. Rebuild the papers

~~~sh
export TEX_BIN="$PWD/runtime/tex/bin/x86_64-linux"
python3 -I -S -B v2/tools/papers.py --out ../retypeset v2/documents/*
for book in bound fixed_mass third petersen_profile cut_height three_colours paths density eight
do
  for lang in en es
  do
    cmp "v2/documents/$book/$lang/${book}_${lang}.pdf" \
        "../retypeset/$book/$lang/${book}_${lang}.pdf"
  done
done
~~~

The script runs pdfLaTeX, BibTeX and two more pdfLaTeX passes. It separately extracts the source archive, typesets it without a bibliography database and compares the PDF, auxiliary labels and bibliography. It checks bilingual numbering, citations, margins and author names. The clock used for reproducible typesetting is fixed, and is not evidence of publication time.

## Previous versions

Use a separate checkout at [v1.1.1](https://github.com/Jotanune/erdos-128-formalization/tree/v1.1.1) or [v1.0.0](https://github.com/Jotanune/erdos-128-formalization/tree/v1.0.0) and follow that version's instructions. The old manifests retain their original scope. The new distribution is indexed by [`v2/MANIFEST.json`](v2/MANIFEST.json).
