# Current bound for Erdős Problem #128 — 4 December 2026

**Javier Núñez Gallego-Albertos**

The current computer-assisted result is **β(G,w) < 477/20000 = 0.02385** for every finite simple triangle-free graph and nonnegative real weights summing to one. Each edge is counted once; a physical half has mass 1/2 and lies between zero and the given weights.

This supplement contains the new written proof, exact rational certificates, physical dependency dossier, sources and verification receipts. It accompanies the separately preserved four-paper scientific suite. It does **not** solve the conjectured bound of **1/50**.

## Read the proof

- [English proof note](papers/en/bound_477_20000_en.pdf) · [LaTeX](papers/en/bound_477_20000_en.tex)
- [Spanish proof note](papers/es/bound_477_20000_es.pdf) · [LaTeX](papers/es/bound_477_20000_es.tex)
- [Written universal argument and interval table](HYBRID_ERIKSSON_GLOBAL/ENTREGA_489/RESULTADO_MUNDIAL_477d20000.md)
- [Physical inequalities and their premises](HYBRID_ERIKSSON_GLOBAL/ENTREGA_489/DEPENDENCIAS_477.md)
- [Immutable certificate manifest](HYBRID_ERIKSSON_GLOBAL/ENTREGA_489/cases_477d20000/FREEZE.json)
- [Two-quartet derivation and independent audit](HYBRID_ERIKSSON_GLOBAL/margin/closure489/S4P_AND_BRANCH477.md)
- [Catalogue completeness and rooted squares](HYBRID_ERIKSSON_GLOBAL/c2_global/finite_lift/CATALOGUE_AND_GRAMS.md)

The density cover has **32 closed intervals**, **33 programs** and **13,530 exact negative host prices** over 410 triangle-free types. One interval is split into two complementary cases with the same pivot, density band and cut floor. There are 13,039 active row occurrences; this is a different count from host prices.

## What is verified

The new Python check authenticates all 189 frozen files, checks every rational price, positive multiplier, endpoint, branch direction and the correspondence of all concrete Lean price lists. It compares producer tables with archived separate-counter receipts. It does **not** reconstruct every physical row from scratch. Those rows have their written derivations and dedicated archived replays; the scopes of those replays are preserved verbatim.

The 33 sign modules were compiled in **Lean 4.21.0**. Their archived axiom output is `[propext, Quot.sound]`; their source hashes and existing object hashes were rechecked for this release. **The complete Lean graph-to-row connection for the 477/20000 theorem remains unfinished.** A new full 33-module elaboration is not claimed here: a local replay attempt met the 60-second per-module limit. That failure does not invalidate the independently checked rational tables or retroactively turn archived compilation into a fresh replay.

The previous universal bound **49/2000 − 2⁻⁷⁰⁰⁰⁰⁰⁰** has a fully assembled formal certificate chain in the earlier release, with its published cut inputs stated explicitly. A later archived formal corollary improves its margin to **2⁻⁴⁰**. These formal results are distinguished from the stronger new computer-assisted bound. No claim of external specialist validation or peer review is made.

## Reproduce the checks

```sh
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
python3 tools/verify_current_bound.py --report current-check.json
```

Only Python's standard library is required for this check. It does not import NumPy, execute a pickle or start a solver. A separate `tools/replay_signs.py` accepts a pinned Lean 4.21.0 executable and, optionally, the matching standard-library object directory; it elaborates the 33 frozen sign instances with one thread and a strict 60-second timeout each. Its success would still not complete the analytic bridge. The earlier release supplies the pinned toolchain and dependency cache; no Mathlib rebuild is needed for these `import Std` instances.

The original research scripts are preserved as evidence, not offered as a portable default entry point. Some contain historical local paths, solver commands or thread settings. Do not execute them blindly: the supported release check above is isolated, read-only on the data, and single-threaded. Independent reproduction of every physical-family coefficient remains a separate task from the table check and is not represented as a new completed replay here.

## Other new and historical material

[CURRENT_RESULTS.md](CURRENT_RESULTS.md) separates accepted results, formal components, numerical experiments and open obligations. The research archive includes unsuccessful attempts and working records; filenames and optimistic headings are not theorem-acceptance criteria. Smaller exploratory thresholds are excluded from the current theorem. The older eight PDFs and four arXiv packages remain byte-identical in the versioned scientific suite; this bilingual note supersedes their dated universal-bound/frontier status where indicated, without rewriting the historical evidence.

The original 2,537 formal modules and 7,329 new declarations refer to the earlier frozen suite, not to independent original theorems and not to a newly completed formal proof of 477/20000. Additional research sources are inventoried separately in SOURCE_SNAPSHOT.json.

## Attribution and availability

The matching-intersection construction and part of the permutation counter reuse Lluis Eriksson's [MIT repository](https://github.com/lluiseriksson/erdos128-matching-intersection), pinned at `b4e09ef25b7f0998e0ae1c01c39f795f07902fdb`. The [MIT notice](HYBRID_ERIKSSON_GLOBAL/ENTREGA_489/ERIKSSON_MIT_LICENSE) is retained. Published cut estimates of Balogh–Clemen–Lidický are identified where used in the physical derivations. The latest related-work status is recorded separately; author-issued claims and model screening are not treated as external peer review.

Computational and AI-assisted tools contributed to exploration, code, formal proof development and exposition. Their use does not replace the exact scopes of the mathematical and formal checks. Sole authorship is Javier Núñez Gallego-Albertos. No new license is assigned to the author's original work. Third-party notices remain applicable.

The GitHub repository remains private at the author's request. The Zenodo record preserves its selected file-access restrictions; publication of its metadata does not make restricted files downloadable. The original 2.38 GB capsule remains intact and is a distinct older archive, not the package for the new bound.
