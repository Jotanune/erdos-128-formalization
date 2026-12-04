# Related-work update — 4 December 2026

The current bound 477/20000 is a stronger computer-assisted assertion with incomplete full Lean physical semantics. It is attributed to Javier Núñez Gallego-Albertos and uses explicitly credited antecedent machinery; no comprehensive priority or independent novelty certification is claimed.

Lluis Eriksson's newer author-issued manuscript [Sparse Halves in Triangle-Free Graphs Below 1/40](https://airr.science/papers/ARR-2026-29E9M584AC9CT82C/versions/v1/) reports 31/1250 = 0.0248 for every finite order, with a separate rational certificate and analytical Lean components. Its own record states that model screening is not peer review. Our archived MIT counter is pinned to [the matching-intersection repository](https://github.com/lluiseriksson/erdos128-matching-intersection) at b4e09ef25b7f0998e0ae1c01c39f795f07902fdb. This attribution is part of the mathematical dependency record, not a claim that the entire antecedent has been independently reviewed here. The exact source version and license are preserved.

The references and status notes below were checked for the earlier scientific release and remain useful historical context; their older closing bound is superseded by this update.

# Related-work check — 4 December 2026

This check concerns attribution and the status stated by primary sources. It does not establish a comprehensive priority search or independently validate another author's entire certificate chain.

| Source | Date / version | Reported bound and scope | Status relevant here |
|---|---|---|---|
| [Krivelevich](https://www.math.tau.ac.il/~krivelev/3.pdf), *On the edge distribution in triangle-free graphs* | JCTB 63 (1995), 245–260 | 1/36 for sparse halves | Published antecedent |
| [Razborov](https://doi.org/10.1070/SM9615), *More about sparse halves in triangle-free graphs* | Sbornik: Mathematics 213(1) (2022), 109–128 | 27/1024 | Published antecedent |
| [Balogh–Clemen–Lidický](https://doi.org/10.1007/978-3-030-83823-2_82), *Max cuts in triangle-free graphs* | EuroComb 2021, 509–514 | Distance-to-bipartiteness estimates 2/47 globally and 1/25 in the stated density regimes | Published external cut input to this release, not a half bound itself |
| [Balogh–Clemen–Lidický–Norin–Volec](https://doi.org/10.1137/22M150767X), *The spectrum of triangle-free graphs* | SIAM J. Discrete Math. 37(2) (2023), 1173–1179 | Least signless eigenvalue at most 15N/94 | Published spectral input |
| [Cai–Chen–Zhang](https://arxiv.org/abs/2610.14503v1) | 2026 preprint | Least signless eigenvalue at most 7N/50 | Preprint input, identified explicitly in conditional consequences |
| [Sarid](https://github.com/aimir/erdos-128-sparse-halves) | Manuscript 4 August 2026 | 131/5000 using a cut input | Author-issued manuscript cited in the papers |
| [Argudo](https://github.com/pma1999/erdos-128-sparse-halves) | Manuscript 9 September 2026 | 2587/100000 using a cut input | Author-issued manuscript cited in the papers |
| [Sonny](https://gocheckyourself.org/reports/gcy-erdos128-0253-v1/), DOI [10.5281/zenodo.24632351](https://doi.org/10.5281/zenodo.24632351) | Manuscript 27 November 2026; the frozen paper bibliography records the deposit as 28 November | 253/10000 for every finite triangle-free graph | Primary source distinguishes exact Python host contractions, Lean finite/algebraic core and unrefereed written bridges; complete Lean host contraction coverage and specialist review are not claimed complete there |
| [Lluis Eriksson](https://airr.science/papers/ARR-2026-23V2TB4BYA9GZBG2/versions/v1/) | 3 December 2026; AIRR v1, repository v1.0.2 | 259/10000 at order seven; 251/10000 at order eight, all finite orders | Author's claim with Lean analytical bridges and separate rational checks; AIRR explicitly says its screening is not peer review |

Eriksson's linked repository tag points to `d13f1f25713df7509a71b565e3f5d40d3847714b`. The primary manuscript record gives SHA-256 `f923b77a834bd25ec40a581513c2b951807d3c6f418bb4402ee18588ca461913`. Sonny's report describes 410 hosts and explicitly separates the scope of its formal core from the contractions checked in Python. These precise scope statements are more informative than treating a repository badge as an external validation.

Our own claimed universal bound is 49/2000 minus the stated explicit positive margin, with the published cut hypotheses exposed. Its full forest instance is connected to the physical inequality in Lean. The four papers also contain structural and spectral results not summarized by a single universal constant. The earlier v1.0.0 release had no dependence on Sonny's or Eriksson's reported improvements; the new v1.1.0 proof explicitly reuses Eriksson's MIT construction and counter, and no assertion of peer review or external specialist validation is made for our own work either. The conjectural 1/50 bound remains open.
