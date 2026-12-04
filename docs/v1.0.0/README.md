<p align="center">
  <img src="docs/images/research-banner.svg" alt="Erdős Problem #128 — Sparse halves in triangle-free graphs. Javier Núñez Gallego-Albertos." width="100%">
</p>

<p align="center">
  <a href="README.es.md">Español</a> ·
  <a href="main_paper/en/main_en.pdf">Main paper</a> ·
  <a href="#the-four-papers">All papers</a> ·
  <a href="REPRODUCING.md">Reproduction</a> ·
  <a href="https://github.com/Jotanune/erdos-128-formalization/releases/tag/v1.0.0">Release v1.0.0</a>
</p>

# Erdős Problem #128: certified bounds and formal proofs

**Javier Núñez Gallego-Albertos**  
Four research articles in English and Spanish, with Lean 4 formalizations, exact rational certificates and reproducible verification artifacts. Scientific release: **4 December 2026**.

The principal result is the universal weighted bound

$$
\boxed{\displaystyle \beta(G,w)<\frac{49}{2000}-2^{-7000000}.}
$$

The proof takes the **published maximum-cut bounds of Balogh, Clemen and Lidický** as explicit external inputs. The subsequent mathematical derivation and the complete **99,075-leaf** certificate instance are connected in Lean.

**The conjectured bound $\beta\le1/50$ remains open.** The stronger universal target $489/20000$ is also still open.

## The problem

[Erdős Problem #128](https://www.erdosproblems.com/128) asks whether every finite simple triangle-free graph on $n$ vertices contains $\lfloor n/2\rfloor$ vertices inducing at most $n^2/50$ edges.

For normalized weights $w_v\ge0$, $\sum_vw_v=1$, a **physical half** is an occupancy $0\le f_v\le w_v$ with $\sum_vf_v=1/2$. We use

$$
E(f)=\sum_{\{u,v\}\in E(G)}f_uf_v,
\qquad \beta(G,w)=\min_f E(f),
\qquad \rho=2E(w).
$$

Each unordered edge is counted once. The papers explain the blow-up, continuity and rounding arguments linking this formulation to vertex subsets. Uniform pentagons and Petersen graphs attain the conjectural value $1/50$.

## The four papers

| Paper | Subject | English | Español |
|---|---|---|---|
| **Certified bounds, spectral level-set methods, and algorithmic barriers** | Universal bounds, rational case splits, physical rounding, SDP and policy counterexamples | [PDF · 40 pp.](main_paper/en/main_en.pdf) · [LaTeX](main_paper/en/main_en.tex) | [PDF · 42 pp.](main_paper/es/main_es.pdf) · [LaTeX](main_paper/es/main_es.tex) |
| **Exact Spectral Bisection and Sparse Halves in Central Cayley Graphs** | Exact spectral formulas, sign eigenvectors and rationality | [PDF · 10 pp.](companions/companion_01_cayley/en/cayley_en.pdf) · [LaTeX](companions/companion_01_cayley/en/cayley_en.tex) | [PDF · 10 pp.](companions/companion_01_cayley/es/cayley_es.pdf) · [LaTeX](companions/companion_01_cayley/es/cayley_es.tex) |
| **Extremal Rigidity and Stability for Sparse Halves in Triangle-Free Graphons** | Measurable equality classification, defect quotients and stability | [PDF · 25 pp.](companions/companion_02_rigidity/en/rigidity_en.pdf) · [LaTeX](companions/companion_02_rigidity/en/rigidity_en.tex) | [PDF · 26 pp.](companions/companion_02_rigidity/es/rigidity_es.pdf) · [LaTeX](companions/companion_02_rigidity/es/rigidity_es.tex) |
| **Spectral Inertia, Linear Balance, and Structural Restrictions on Minimal Counterexamples** | Inertia, balance, small supports, separators and model gluing | [PDF · 15 pp.](companions/companion_03_inertia_structure/en/inertia_en.pdf) · [LaTeX](companions/companion_03_inertia_structure/en/inertia_en.tex) | [PDF · 16 pp.](companions/companion_03_inertia_structure/es/inertia_es.pdf) · [LaTeX](companions/companion_03_inertia_structure/es/inertia_es.tex) |

Each English directory contains a tested **arXiv source package**, with its compiled bibliography and cited ancillary files. The eight PDFs and four submission packages retain the bytes of the frozen scientific release.

## Results and scope

| Result | Scope and evidence |
|---|---|
| **Universal bound with an explicit margin** | Published cut inputs; **99,075 exact leaves**, split as 189 + 98,886, including closed subdivision boundaries and the shifted threshold |
| **Progress toward $489/20000$** | Frontier **123 → 57 → 44 → 19 → 16**; **17 coloured duals**, 76,196 positive linear multipliers, Gram blocks and projections connected to the original branches; **867** incoming leaves excluded |
| **Spectral transfer** | $q_{\mathrm{SDP}}\le15/188$ from the published signless-Laplacian theorem; $q_{\mathrm{SDP}}\le7/100$ under the stronger cited preprint hypothesis, sharp on uniform Higman–Sims |
| **Physical half constructions** | Cut-based density windows, odd-clip repair, level-set recombination and additive rounding, each with its stated hypotheses |
| **Structural results** | Exact Cayley formulas, measurable rigidity and stability, inertia and balance restrictions, and model gluing; external classification, catalogue and compactness inputs remain explicit |
| **Algorithmic barriers** | Exact counterexamples to specified spectral and martingale policies; these refute those policies, not Erdős's conjecture |

The main paper includes the two regional cut results with their complete degree, connectivity and minimum-cut hypotheses. The stronger frontier still has **16 origins and 3,208 leaves open** at the agreed research cutoff.

Finite benchmarks have their own scope: **42/42** selected critical-window controls have physical-half budgets below $3/125$, with **31** budgets at most $1/50$. The 70-control table gives **62 exact optima and 8 rational brackets**. The spherical census contains **1,945 entries and 1,944 distinct labelled normalized weighted graphs**, with maximum $7/100$; two Petersen entries coincide after normalization. Uncoloured order-eight SDP diagnostics are identified as **numerical evidence**.

## Formal verification

| Component | Release inventory |
|---|---|
| Lean | **4.21.0** |
| Mathlib | Commit <code>308445d7985027f538e281e18df29ca16ede2ba3</code> |
| Research modules | **2,537**: 2,443 new + 94 historical |
| New checked declarations | **7,329**, including definitions, helper lemmas, data and certificate checks |
| Axiom evidence | Literal <code>#print axioms</code> output and per-module compilation receipts |

**7,329 declarations do not mean 7,329 independent original mathematical theorems.**

The receipts distinguish standard foundations—<code>propext</code>, <code>Quot.sound</code>, <code>Classical.choice</code>—from compiled finite evaluation through <code>Lean.ofReduceBool</code>. The latter occurs directly or transitively in **1,068 new declarations**, and in **19 historical modules**. External mathematical inputs are typed hypotheses of the relevant results. The library uses no <code>sorry</code>, <code>admit</code> or new axiom declarations.

See the [verification scope and trust base](VERIFICATION.md), [formal manifest](audit/lean_suite_manifest.json), [new research sources](proofs/suite/) and [historical sources](proofs/historical/). File integrity authenticates archived evidence; fresh elaboration is a separate operation.

## Reproduce the release

With access to the repository, GitHub CLI and Python 3.11 or newer:

~~~sh
gh repo clone Jotanune/erdos-128-formalization
cd erdos-128-formalization
git checkout v1.0.0
python3 tools/verify_publication.py
~~~

For complete reconstruction, download the pinned support asset and follow [REPRODUCING.md](REPRODUCING.md). It gives separate commands for **fresh Lean elaboration**, **exact regional replay**, and **rebuilding the eight papers and four arXiv submissions**. Lean replay runs one module and one thread at a time; released proof objects are comparison targets, not proof inputs.

The [release](https://github.com/Jotanune/erdos-128-formalization/releases/tag/v1.0.0) includes the four English PDFs, four arXiv packages, the universal forest, the 17 dual certificates, manifests, checksums and reproduction support. [PUBLICATION_MANIFEST.json](PUBLICATION_MANIFEST.json) records distributed paths and SHA-256 hashes. The original capsule remains intact offline; its digest, distribution policy and Zenodo plan are in [DISTRIBUTION.md](DISTRIBUTION.md).

Documentation may improve on <code>main</code>; the **v1.0.0 tag and scientific assets remain frozen**.

## Literature and open questions

The bibliography distinguishes published antecedents—Krivelevich's $1/36$ and [Razborov's $27/1024$](https://doi.org/10.1070/SM9615)—from the published [cut](https://doi.org/10.1007/978-3-030-83823-2_82) and [spectral](https://doi.org/10.1137/22M150767X) inputs used here. The stronger [Cai–Chen–Zhang spectral input](https://arxiv.org/abs/2610.14503v1) is identified as a preprint.

[Sonny's November 2026 deposit](https://gocheckyourself.org/reports/gcy-erdos128-0253-v1/) reports $253/10000$; [Lluis Eriksson's 3 December 2026 manuscript](https://airr.science/papers/ARR-2026-23V2TB4BYA9GZBG2/versions/v1/) reports $259/10000$ at order seven and $251/10000$ at order eight. Their reported proof/checker boundaries and review status are recorded in [RELATED_WORK.md](RELATED_WORK.md). We have not independently replayed their full certificates, and our results do not depend on them.

The principal open targets are the sharp **$1/50$ conjecture**, the remaining **$489/20000$ regions**, and physical rounding mechanisms with sufficient universal balance guarantees. Certified failures of existing policies constrain those approaches; they do not settle the conjecture.

## Authorship, transparency and citation

The sole scientific author is **Javier Núñez Gallego-Albertos**. Computational and AI-assisted tools contributed to certificate searches, adversarial tests, verification code, Lean formalization and drafting. This is an author-issued release; automated verification and AI assistance are not claims of peer review or independent specialist validation.

Use [CITATION.cff](CITATION.cff) to cite the release and the papers' bibliographies to credit the underlying literature. No license has been assigned to the author's original work. Dependencies retain their original [licenses](runtime/licenses/) and [notices](THIRD_PARTY_NOTICES.md).
