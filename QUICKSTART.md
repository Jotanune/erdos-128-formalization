# Reviewing the sparse-half bound

[Español](QUICKSTART.es.md) · [Nine papers](v2/ARTICLES.md) · [Proof map](FORMAL_MAP.md)

**A · Read the argument.** Erdős asks whether every triangle-free graph on n vertices has a set of floor(n/2) vertices spanning at most n²/50 edges. The [main paper](v2/documents/bound/en/bound_en.pdf) proves the strict upper bound 23n²/1000 for positive n. The conjecture remains open. In [Final.lean](v2/formal/src/Bound23/Final.lean), read original at line 37. The weights may vanish. Each edge occurs twice inside the sum, hence the factor 1/2. Compare finite_strict and finite_weak at lines 45 and 51 before comparing odd orders or the empty graph.

**B · Check integrity.** In a clean checkout use CPython 3.12 and run `python -I -S -B v2/tools/verify.py`. For the full maintenance clone also install `python -m pip install -r maintenance/requirements.txt` in a virtual environment and run `python maintenance/check.py` and `python maintenance/privacy.py`. Keep the Git history for these two commands.

**C · Recompute.** Follow [steps 2 and 3](REPRODUCING.md) in this checkout, using the three released supplements. Compare every coordinate with the Lean input words using `--full --crosswalk`, then run the independent readers. A sign check alone cannot justify applying an inequality to a graph.

**D · Rebuild.** Follow steps 4 and 5 in the same guide. Use the fixed Linux environment, Lean 4.21.0 and the stated Mathlib revision. [Lake](maintenance/lake/README.md) provides a shorter inspection path after the main build. Check the [trust boundary](VERIFICATION.md), especially compiled evaluation. The universal theorem has no external maximum-cut assumption.

For a first technical review, trace weighted through Lanes.complete and paid. Compare the parallel single-interval theorem program_bound. Test whether the intervals cover both endpoints and whether the physical inequalities imply each row before inspecting terminal signs. Then follow the separate rounding argument. [Measurements and limitations](REPRODUCTION_REPORT.md) distinguish this review from the release build.

Cite Javier Núñez Gallego-Albertos, the paper title and language, release 2.0.0 and [the version DOI](https://doi.org/10.5281/zenodo.25121164). [BibTeX](v2/articles.bib) refers to the published files. Identify local corrections separately by commit.
