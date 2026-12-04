![Erdős Problem 128 — sparse halves](docs/images/research-banner.svg)

# Sparse halves in triangle-free graphs

**Javier Núñez Gallego-Albertos** · [Español](README.es.md) · [Zenodo](https://doi.org/10.5281/zenodo.24833292) · [Reproduction](REPRODUCING.md)

The current computer-assisted universal bound is

$$\boxed{\beta(G,w)<\frac{477}{20000}=0.02385.}$$

The conjectured **1/50 remains open**. The result applies to finite simple triangle-free graphs with nonnegative real weights summing to one. Each edge is counted once; a physical half has total mass 1/2 and lies between zero and those weights.

**Read the new proof:** [English PDF](current_release/papers/en/bound_477_20000_en.pdf) · [Spanish PDF](current_release/papers/es/bound_477_20000_es.pdf) · [exact certificates](current_release/HYBRID_ERIKSSON_GLOBAL/ENTREGA_489/cases_477d20000/FREEZE.json) · [physical premises](current_release/HYBRID_ERIKSSON_GLOBAL/ENTREGA_489/DEPENDENCIAS_477.md).

## The result and the evidence

| Layer | Current scope |
|---|---|
| Written computer-assisted proof | 32 closed density intervals, 33 rational programs and 13,530 strictly negative host prices on 410 triangle-free types |
| New release check | All 189 immutable certificate files, exact signs, positive multipliers, density boundaries, both complementary cases and the concrete Lean tables |
| Lean for the new bound | 33 sign modules compiled in Lean 4.21.0; source/object identities and literal axiom logs checked; **the full physical graph-to-row connection remains unfinished** |
| Earlier formal result | Fully assembled universal forest for 49/2000 − 2⁻⁷⁰⁰⁰⁰⁰⁰, using explicit published cut inputs; a later archived corollary improves the margin to 2⁻⁴⁰ |
| External validation | No claim of peer review or independent specialist validation of this research |

The new check authenticates archived independent counting receipts; it is not a new from-scratch replay of every physical-family coefficient. The first local replay attempt met the timeout; a subsequent fresh replay compiled all 33 modules and their conjunction successfully within 60 seconds each, with standard axioms only. [Fresh compiler receipts](lean_bound_477_20000/verification/fresh-compilation.json). [Verification scopes](VERIFICATION.md) describe what each command actually establishes.

The new result implies the former 489/20000 frontier mathematically. The dated four-paper suite retains its historical 16-origin/3,208-leaf status; this note supersedes that status without altering its frozen evidence. Smaller exploratory thresholds in working files are not accepted universal results. [Current results register](current_release/CURRENT_RESULTS.md).

## Papers and proof material

The four original articles, their eight PDFs, sources and four arXiv submission packages are preserved byte-for-byte. The bilingual bound note is the current supplement to all four. Their structural, Cayley, spectral and barrier results retain the hypotheses stated in the articles.

| Article | English | Español | Scope of the dated article |
|---|---|---|---|
| Sparse halves: cuts, spectrum, SDP and formal barriers | [PDF](main_paper/en/main_en.pdf) · [LaTeX](main_paper/en/main_en.tex) | [PDF](main_paper/es/main_es.pdf) · [LaTeX](main_paper/es/main_es.tex) | General four-paper synthesis; read with the new bound note |
| Central Cayley graphs | [PDF](companions/companion_01_cayley/en/cayley_en.pdf) · [LaTeX](companions/companion_01_cayley/en/cayley_en.tex) | [PDF](companions/companion_01_cayley/es/cayley_es.pdf) · [LaTeX](companions/companion_01_cayley/es/cayley_es.tex) | Exact spectral bisection and arithmetic obstructions |
| Rigidity and stability | [PDF](companions/companion_02_rigidity/en/rigidity_en.pdf) · [LaTeX](companions/companion_02_rigidity/en/rigidity_en.tex) | [PDF](companions/companion_02_rigidity/es/rigidity_es.pdf) · [LaTeX](companions/companion_02_rigidity/es/rigidity_es.tex) | Equality models, local stability and measurable structure |
| Inertia and minimal counterexamples | [PDF](companions/companion_03_inertia_structure/en/inertia_en.pdf) · [LaTeX](companions/companion_03_inertia_structure/en/inertia_en.tex) | [PDF](companions/companion_03_inertia_structure/es/inertia_es.pdf) · [LaTeX](companions/companion_03_inertia_structure/es/inertia_es.tex) | Spectral inertia, balance, small supports and gluing |

## Reproduce the checks

```sh
git clone https://github.com/Jotanune/erdos-128-formalization.git
cd erdos-128-formalization
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
python3 current_release/tools/verify_current_bound.py --report current-check.json
python3 tools/verify_publication.py
```

The first mathematical check uses Python's standard library and starts no solver. The second authenticates the selected distribution and the earlier complete formal suite's archived acceptance receipts; it does not re-elaborate Lean. [REPRODUCING.md](REPRODUCING.md) gives the pinned Lean/Mathlib environment, fresh-proof commands, exact regional replays and document reconstruction instructions. Historical research scripts may contain local paths, solver commands or obsolete thread settings: the supported release entry points are identified explicitly.

The earlier suite comprises **2,537 research modules**, including 94 historical modules, and **7,329 new formal declarations**. Declarations include definitions, data and supporting lemmas; they are not 7,329 independent original mathematical theorems. Those counts describe the earlier frozen suite, not a fully formalized proof of the new bound. The new research archive is inventoried separately.

## Attribution and trust

[Full credits and primary references](ACKNOWLEDGMENTS.md) · [Lean 4.21.0 sign-checking project](lean_bound_477_20000/README.md)

The new argument reuses and extends [Lluis Eriksson's MIT matching-intersection construction and exact counter](https://github.com/lluiseriksson/erdos128-matching-intersection), pinned at `b4e09ef25b7f0998e0ae1c01c39f795f07902fdb`. Its MIT notice is retained. [Related work](RELATED_WORK.md) distinguishes published results, author-issued claims and model screening. Balogh–Clemen–Lidický cut estimates are explicit external inputs where invoked; published BCLNV spectral consequences remain distinct from CCZ preprint consequences and external rounding laws.

Computational and AI-assisted tools contributed to certificate exploration, code, formal proof development and exposition. They do not replace the verification scopes above. Standard Lean foundations and uses of compiled finite evaluation are listed in the formal receipts. No new license has been assigned to the author's original work; [third-party notices](THIRD_PARTY_NOTICES.md) preserve the applicable dependency terms.

## Versions, access and open questions

- [New Zenodo version](https://doi.org/10.5281/zenodo.24833292): bound note, exact certificates, sources and manifests.
- [Earlier Zenodo version](https://doi.org/10.5281/zenodo.24823078): unchanged 2.38 GB scientific capsule, SHA-256 `ccfe843e4683fb265c745950a84e3d5ba70925451b00a38fd8b2218a8089d088`.
- [GitHub releases](https://github.com/Jotanune/erdos-128-formalization/releases): versioned source and document artifacts. The repository is now **public** at the author's request. Zenodo file-access restrictions remain in place; the proof notes and source certificates are publicly available here.

The conjectural value 1/50, the complete Lean bridge for the new physical rows, and independent specialist validation remain outstanding. Historical experiments and discarded methods are retained as research records, not promoted to proved theorems. Use [CITATION.cff](CITATION.cff) for attribution and [DISTRIBUTION.md](DISTRIBUTION.md) for inventories, integrity and the division between Git sources, release assets and the intact local capsule.
