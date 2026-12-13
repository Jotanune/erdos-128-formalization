# Sparse halves in triangle-free graphs

[Start here](QUICKSTART.md) · [Theorem map](FORMAL_MAP.md) · [Maintenance audit](AUDIT_FINAL.md)

Local review candidate. The DOI and release links below refer to the unchanged public edition.

**Javier Núñez Gallego-Albertos** · [Español](README.es.md) · [Research archive](https://doi.org/10.5281/zenodo.25121164) · [Download v2.0.0](https://github.com/Jotanune/erdos-128-formalization/releases/tag/v2.0.0)

**Every triangle-free graph on $n>0$ vertices has $\lfloor n/2\rfloor$ vertices spanning fewer than $23n^2/1000$ edges.** The proof works with real vertex weights, including zero weights. [Erdős Problem #128](https://www.erdosproblems.com/128) asks for at most $n^2/50$. That question remains open.

[Read the proof](v2/documents/bound/en/bound_en.pdf) · [Inspect the Lean theorem](v2/formal/src/Bound23/Final.lean) · [Check the computations](REPRODUCING.md) · [Review the assumptions](VERIFICATION.md) · [Formal evidence](v2/COMPUTATION.md)

## Why the number 1/50?

Give five independent sets mass $1/5$ each and join successive sets around a pentagon. Number the sets cyclically from 1 to 5. Take sets 1 and 3 and half of set 4. Their total mass is $1/2$ and only the edges from 3 to 4 contribute to the cost, which is $1/50$. This is optimal on that example. The conjecture asks whether every triangle-free graph admits a half at least as sparse.

More precisely, let $G$ be a finite simple triangle-free graph, with $w_v\ge 0$ and $\sum_v w_v=1$. Count each edge once. This archive proves

$$
\beta(G,w)=\min_{\substack{0\le f_v\le w_v \\ \sum_v f_v=1/2}}
\sum_{\{u,v\}\in E(G)}f_u f_v < \frac{23}{1000}.
$$

The floor in the finite result comes from rounding a physical half. For the empty graph the weak inequality holds. There is no divisibility assumption.

## How to read the proof

Suppose every half costs at least $23/1000$. Choose a small sample by drawing vertices independently **with replacement**, record its edges and use the neighbourhoods of the sample to build tentative halves. The cost of reaching mass $1/2$ is the main difficulty. A [fixed-mass selection theorem](v2/documents/fixed_mass/en/fixed_mass_en.pdf) allows a part of the graph to be held in reserve, with prescribed marginals. The resulting inequalities and conditional squares give a lower estimate for a single quantity. An exact computation gives a strictly smaller upper estimate on each of six closed density intervals.

The two estimates use **the same 13,008 summands**. Lean derives the restrictions on actual samples, converts them to coefficients and proves the contradiction. The [formal entry point](v2/formal/src/Bound23/Final.lean) takes the graph, absence of triangles and the probability weights. The partition estimates used in the written argument, due to [Balogh, Clemen and Lidický](https://doi.org/10.1016/j.ejc.2023.103841), are [proved in the archive](v2/formal/src/Balance/Main.lean). Large finite calculations use compiled evaluation in Lean 4.21.0. This adds compiler trust, recorded by `Lean.ofReduceBool`. See the [literal axiom reports](v2/reference/print-axioms.txt) and the [independent internal arithmetic review](v2/review/public/REVIEW.md).

## Nine papers

Each title opens the English PDF. The Spanish editions have the same mathematical numbering. The [article index](v2/ARTICLES.md) links the sources, submission packages, formal statements and internal reports.

| Paper | Main result | Spanish |
|---|---|---|
| [Sparse halves below 23/1000](v2/documents/bound/en/bound_en.pdf) | The strict weighted and finite bounds above | [ES](v2/documents/bound/es/bound_es.pdf) |
| [Selections with prescribed marginals](v2/documents/fixed_mass/en/fixed_mass_en.pdf) | Sharp expected cost $8h^3/(27M)$ at mass $h$ in total mass $M$ | [ES](v2/documents/fixed_mass/es/fixed_mass_es.pdf) |
| [The one-third threshold](v2/documents/third/en/third_en.pdf) | The $1/50$ bound under a sufficiently small mean degree deficit, with rigidity at minimum degree $1/3$ | [ES](v2/documents/third/es/third_es.pdf) |
| [The bipartisation profile](v2/documents/petersen_profile/en/petersen_profile_en.pdf) | A sharp curve through internal cost $3/100$ and linear stability at the Petersen graph | [ES](v2/documents/petersen_profile/es/petersen_profile_es.pdf) |
| [Maximum cuts and neighbourhood moments](v2/documents/cut_height/en/cut_height_en.pdf) | Third-order sufficient conditions for $1/50$ | [ES](v2/documents/cut_height/es/cut_height_es.pdf) |
| [Three colours](v2/documents/three_colours/en/three_colours_en.pdf) | Strict $1/50$ for three-colourable graphs with at most $4859n^2/40000$ edges | [ES](v2/documents/three_colours/es/three_colours_es.pdf) |
| [Strong paths and quadrilaterals](v2/documents/paths/en/paths_en.pdf) | A bound on induced path extension and equality in a density-dependent quadrilateral inequality | [ES](v2/documents/paths/es/paths_es.pdf) |
| [Low density](v2/documents/density/en/density_en.pdf) | Strict $1/50$ for triangle-free graphs with at most $7751n^2/80000$ edges, with a weighted version for fractional edges | [ES](v2/documents/density/es/density_es.pdf) |
| [A cyclic square on eight vertices](v2/documents/eight/en/eight_en.pdf) | A dissociated, exchangeable triangle-free law passes the common-root tests through order eight but admits no infinite exchangeable extension | [ES](v2/documents/eight/es/eight_es.pdf) |

Some results concern general graphons. Their measure-theoretic and stability arguments have a different formal scope from the finite results. The [verification guide](VERIFICATION.md) describes the distinction paper by paper.

## Checking and citing this version

A checkout at `v2.0.0` contains all nine papers and the Lean sources. Run `python3 -I -S -B v2/tools/verify.py` with Python 3.12 to check the source inventory and recorded evidence. Download the three [supplemental assets](DISTRIBUTION.md) for the numerical data, exact readers and compilation receipts. [Reproduction instructions](REPRODUCING.md) cover a fresh Lean build, proof-dependency audit and PDF regeneration. Verification does not require an optimiser.

Cite **Javier Núñez Gallego-Albertos**, the relevant paper title, version 2.0.0 and [doi:10.5281/zenodo.25121164](https://doi.org/10.5281/zenodo.25121164). [BibTeX](v2/articles.bib) · [Citation metadata](CITATION.cff) · [Prior versions](PUBLICATION_STATUS.md) · [Changes](v2/CHANGELOG.md)

These are research preprints. Computational and AI assistance was used in mathematical exploration, writing proof code, preparing the manuscripts and internal review. The checks reported here were carried out within the project. No external peer review or priority claim is implied. Several formal declarations can contribute to one mathematical result.

[Related work](RELATED_WORK.md) · [Attribution](ACKNOWLEDGMENTS.md) · [Third-party notices](THIRD_PARTY_NOTICES.md) · [Historical register](v2/heritage/INVENTORY.md)

The earlier four-paper collection, spectral and structural work, and the previous $477/20000$ release retain their historical scope. Work towards $229/10000$ remains partial. No licence has been added to the author's original work.
