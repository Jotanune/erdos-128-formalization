# Sparse halves in triangle-free graphs: certified bounds and formal proofs

**Javier Núñez Gallego-Albertos** · Scientific release **v1.0.0**, 4 December 2026  
[Español](README.es.md) · [Papers](#the-four-papers) · [Reproduction](REPRODUCING.md) · [Verification scope](VERIFICATION.md)

This repository records four research articles, their Lean 4 proofs and exact rational certificates for Erdős Problem #128. The principal result is the universal weighted bound

$$\boxed{\displaystyle \beta(G,w)<\frac{49}{2000}-2^{-7000000}.}$$

The proof uses the published maximum-cut bounds of Balogh, Clemen and Lidický as explicit external mathematical inputs. The subsequent derivation, including the complete numerical instance of the rational subdivision certificate, is formalized. **This does not resolve the conjectured bound $\beta\le1/50$, which remains open.** This is an author-issued scientific release; it is not a claim of journal peer review or validation by outside researchers. Repository visibility is currently private at the author's request.

## The problem and normalization

Erdős Problem #128 asks whether every finite simple triangle-free graph on $n$ vertices has $\lfloor n/2\rfloor$ vertices inducing at most $n^2/50$ edges. In the weighted formulation, $w_v\ge0$, $\sum_vw_v=1$, and a physical half is a vector $0\le f_v\le w_v$ with $\sum_vf_v=1/2$. We use

$$E(f)=\sum_{\{u,v\}\in E(G)}f_uf_v,\qquad \beta(G,w)=\min_fE(f),\qquad \rho=2E(w).$$

Each unordered edge is counted once. Zero-weight vertices may be removed. The papers explain the blow-up, continuity and rounding steps relating weighted halves to finite vertex subsets. Uniform pentagons and Petersen graphs explain the sharp conjectural constant $1/50$.

## The four papers

| Article | English | Español | EN / ES pages | Subject |
|---|---|---|---:|---|
| Certified bounds, spectral level-set methods, and algorithmic barriers for sparse half-subgraphs in triangle-free graphs | [PDF](main_paper/en/main_en.pdf) · [LaTeX](main_paper/en/main_en.tex) | [PDF](main_paper/es/main_es.pdf) · [LaTeX](main_paper/es/main_es.tex) | 40 / 42 | Universal rational bounds, spectral transfers, physical rounding, SDP comparisons and certified algorithmic failures |
| Exact Spectral Bisection and Sparse Halves in Central Cayley Graphs | [PDF](companions/companion_01_cayley/en/cayley_en.pdf) · [LaTeX](companions/companion_01_cayley/en/cayley_en.tex) | [PDF](companions/companion_01_cayley/es/cayley_es.pdf) · [LaTeX](companions/companion_01_cayley/es/cayley_es.tex) | 10 / 10 | Exact sign eigenvectors, central Cayley graphs, rationality and eight-phase constructions |
| Extremal Rigidity and Stability for Sparse Halves in Triangle-Free Graphons | [PDF](companions/companion_02_rigidity/en/rigidity_en.pdf) · [LaTeX](companions/companion_02_rigidity/en/rigidity_en.tex) | [PDF](companions/companion_02_rigidity/es/rigidity_es.pdf) · [LaTeX](companions/companion_02_rigidity/es/rigidity_es.tex) | 25 / 26 | Measurable equality classification, pentagon and Petersen models, defect quotients and stability windows |
| Spectral Inertia, Linear Balance, and Structural Restrictions on Minimal Counterexamples | [PDF](companions/companion_03_inertia_structure/en/inertia_en.pdf) · [LaTeX](companions/companion_03_inertia_structure/en/inertia_en.tex) | [PDF](companions/companion_03_inertia_structure/es/inertia_es.pdf) · [LaTeX](companions/companion_03_inertia_structure/es/inertia_es.tex) | 15 / 16 | Inertia, balance, small supports, separators and gluing equality models |

Each English directory also contains its tested `arxiv_*_en_source.tar.gz`, with a compiled bibliography and real ancillary files. The eight PDFs and four submission archives are unchanged from the final scientific capsule.

## Results and their scope

The universal cutting argument verifies **99,075 rational leaves** in two roots, with **189** and **98,886** leaves. It checks subdivisions, their closed boundaries and the exact shifted threshold, rather than merely compiling a generic certificate reader. The original four-dimensional volume is $19/58750$.

For the stronger target $489/20000$, the recorded frontier is **123 → 57 → 44 → 19 → 16** origins. The final **17 coloured dual certificates** connect **76,196 positive linear multipliers**, their Gram blocks, projections and rational ceilings to the original branches, excluding **867** incoming leaves. **16 origins and 3,208 leaves remain open** at the agreed research cutoff. This regional progress is not a universal proof at $489/20000$.

The main article also contains the two regional cut results and their full hypotheses, including degree caps, connectivity and minimum-cut quantifiers where required. Spectral transfer gives $q_{\rm SDP}\le15/188$ from the published signless-Laplacian theorem; $q_{\rm SDP}\le7/100$ uses the stronger cited preprint hypothesis and is sharp on uniform Higman–Sims. Cut-based density windows, physical odd-clip repair, level-set recombination, additive rounding and exact policy counterexamples have their own stated assumptions. They should not be read as universal guarantees for the failed heuristics.

All **42** selected controls in the critical density window have certified physical-half budgets below $3/125$; **31** budgets are at most $1/50$. The broader 70-control table has **62 exact optima and 8 rational brackets**. The spherical census has **1,945 entries, representing 1,944 distinct labelled normalized weighted graphs**: two Petersen entries coincide after normalization. The maximum is $7/100$. These finite populations are not a universal graph census.

The Cayley article proves an exact spectral formula under its representation hypotheses. The rigidity article treats measurable equality and the explicitly conditioned stability transfers. The inertia article supplies structural restrictions and model-gluing results, with the finite catalogue and separator inputs identified where used. Order-eight uncoloured SDP diagnostics remain numerical evidence, not rationally certified universal theorems.

## Formal verification and reproducibility

The release contains **2,537 research modules**: **2,443 new modules and 94 archived modules**, using **Lean 4.21.0** and **Mathlib commit `308445d7985027f538e281e18df29ca16ede2ba3`**. The new library contains **7,329 checked declarations**. This count includes definitions, helper lemmas, data and certificate checks; it is **not** a count of independent original mathematical theorems.

The formal receipts record literal `#print axioms` output. Standard foundations (`propext`, `Quot.sound`, `Classical.choice`) are distinguished from compiled finite evaluation (`Lean.ofReduceBool`), including inherited dependencies. There are **1,068 new declarations** with the latter dependency; **19 of the 94 archived modules** use it. Published results, preprint statements, graphon compactness/classification inputs and any separately supplied finite theorem are explicit typed hypotheses where invoked. No new axioms or unfinished proofs are used to conceal missing arguments. See [VERIFICATION.md](VERIFICATION.md).

Start with the inexpensive source-and-inventory check:

```sh
python3 tools/verify_publication.py
```

For full reconstruction, follow [REPRODUCING.md](REPRODUCING.md). The release support asset supplies one pinned dependency environment and comparison objects without putting caches or generated objects in Git history. Fresh Lean replay rebuilds the research sources, one module and one thread at a time; it does not use the comparison objects as proof inputs. The original exact regional auditors and the eight paper builds have separate commands.

The original **2,379,536,456-byte** scientific capsule remains intact offline, SHA-256 **`ccfe843e4683fb265c745950a84e3d5ba70925451b00a38fd8b2218a8089d088`**. It exceeds GitHub's 2 GiB single-release-asset limit and contains private historical material. It has not been uploaded wholesale. [The distribution policy](DISTRIBUTION.md) distinguishes scientific sources, necessary support, excluded historical material and the later Zenodo deposit.

## Related work

The articles cite Krivelevich's published $1/36$ bound and Razborov's published $27/1024$ bound ([2022 paper](https://doi.org/10.1070/SM9615)), as well as the cut theorem of [Balogh–Clemen–Lidický](https://doi.org/10.1007/978-3-030-83823-2_82) and the published spectral theorem of [Balogh–Clemen–Lidický–Norin–Volec](https://doi.org/10.1137/22M150767X). The stronger spectral input of [Cai–Chen–Zhang](https://arxiv.org/abs/2610.14503v1) is identified as a preprint input.

Recent author-issued reports must be distinguished from refereed literature. [Sonny's deposit](https://gocheckyourself.org/reports/gcy-erdos128-0253-v1/) (manuscript dated 27 November 2026; DOI [10.5281/zenodo.24632351](https://doi.org/10.5281/zenodo.24632351)) reports $253/10000$ for all finite triangle-free graphs, with exact Python contractions, a Lean finite/algebraic core and unrefereed written bridges. [Lluis Eriksson's 3 December 2026 manuscript](https://airr.science/papers/ARR-2026-23V2TB4BYA9GZBG2/versions/v1/) reports $259/10000$ at order seven and $251/10000$ at order eight; its [repository release](https://github.com/lluiseriksson/erdos-128-sparse-halves/releases/tag/v1.0.2) supplies Lean analytical bridges and separate rational verification. We have checked those sources' stated scope, not independently replayed their full certificates. Neither announcement is represented here as specialist peer review. Our proofs do not depend on these reports. [Literature check](RELATED_WORK.md), current to 4 December 2026.

## Transparency, citation and rights

Computational and AI-assisted tools contributed to certificate searches, adversarial tests, verification code, Lean formalization and drafting. Formal and rational checks certify the specific statements and data described in the papers; AI assistance is not independent scholarly validation. The sole scientific author is **Javier Núñez Gallego-Albertos**, as in all eight editions.

Use [CITATION.cff](CITATION.cff) for this release and the bibliographies for the underlying literature. No license has been assigned to the author's original work. Third-party components retain their own licenses under [runtime/licenses](runtime/licenses); see [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md). An archive or repository timestamp establishes availability of those bytes, not a judgment of originality or correctness.

The $1/50$ conjecture, the complete $489/20000$ frontier, and the remaining universally valid physical rounding mechanisms are open. Failed policies and relaxation barriers are recorded as mathematical limitations, not as counterexamples to Erdős's conjecture.
