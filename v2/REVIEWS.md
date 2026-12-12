# Guides to the internal reviews

These reports document separate reconstructions, arithmetic checks and editorial readings within the research project. AI tools assisted both the primary work and these checks. A separate computation within the same project can catch an indexing or modelling error. It cannot confer external peer review. The evidence below is arranged by the question a reader might want to test.

## Does the theorem really start at a graph?

Read the [mathematical report](third-review/REVIEW.md) or its [Spanish edition](third-review/REVISION.es.md) alongside the [formal inventory](heritage/THRESHOLD_FORMAL.md). The [principal theorem](formal/src/Bound23/Final.lean) displays the triangle condition, nonnegative weights, normalization, exact half and unordered cost. The [reachability table](reference/principal.json) lists which finite computations its proof terms actually use.

The [independent rational replay](review/public/REVIEW.md), also [in Spanish](review/public/REVIEW.es.md), uses a different representation. Its output concerns the numerical part of the proof. In particular, its message about mathematical inputs describes what the Python readers take for granted. The partition estimates are proved separately in Lean. [Replay transcript](reference/rational/replay.txt) · [Input and reader record](reference/rational/record.json) · [Term-by-term comparison](crosswalk.json).

| Question | Evidence |
|---|---|
| Do sampling and Gram weights agree for ordered, repeated labels? | [Permutation reconstruction](heritage/GRAM_REVIEW.md), [second calculation](third-review/check_gram.py) |
| Are the support charges, signed links and objectives paid? | [Physical argument](review/accord/PROOF.md), [coefficient check](heritage/verify_support_charges.py) |
| Do local prices use admissible physical halves? | [Physical bridges](heritage/BRIDGES_REVIEW.md), [six price families](review/payments/REVIEW.md), [piecewise lower bounds](review/curves/PROOF.md) |
| What if a price depends on a choice of branch? | [Branch proofs](review/fork/report/PROOF.md), [independent reader](heritage/verify_branch_prices.py) |
| Are the quota restrictions, reserve and higher-order projections consistent? | [Quota report](heritage/CHAMBERS_REVIEW.md), [second calculation](third-review/check_quotas.py), [nine- and ten-position checks](heritage/PROJECTION_REVIEW.md) |
| How are signs, ceilings and the whole density cover reconciled? | [Reversal of the numerical representation](review/threshold/REVIEW.md), [alternate ceiling reader](third-review/check_ceilings.py), [negative controls](third-review/controls.json) |
| Do the papers and formal statements agree? | [Bilingual main-text review](review/bound/REVIEW.md), [formula and file references](review/bound/correspondence.json) |

### Two errors a replay must detect

For a construction specified only on positive mass, treating the same formula as an admissible occupation at an isolated zero-weight position of the measure can give a negative value. The proof makes the zero-mass convention explicit. This step matters even when an integral would ignore that position, because admissibility is a pointwise condition.

A price can have been constructed using a longer interval than the interval where it is used. Replacing the original anchor by the truncated endpoint in the ten-position check gives 4,183 negative residuals. The proof retains the original anchor. The [projection review](heritage/PROJECTION_REVIEW.md) records the adverse calculation.

## Other papers

| Paper | Mathematical review | Computational and formal review |
|---|---|---|
| Fixed mass | [Selection and sharpness](review/mass/REVIEW.md), [second reading](heritage/FIXED_MASS_REVIEW.md) | [Seven-position calculation](review/balance/referee/REVIEW.md), [partition charges](review/balance/technical/CUTS.md), [squares](heritage/BALANCE_GRAM_REVIEW.md) and [cuts](heritage/BALANCE_CUT_REVIEW.md) |
| One third | [Review](heritage/third_review/THIRD_REVIEW_EN.md), [revisión](heritage/third_review/THIRD_REVIEW_ES.md) | [Formal scope](heritage/third_review/THIRD_FORMAL_REVIEW.md), [independent finite tests](heritage/third_review/independent.py), [finite supplement](heritage/third_review/THIRD_ADDENDUM.md) |
| Bipartisation | [Profile and stability](review/referees/PETERSEN_PROFILE.md), [earlier revision](review/petersen-update/REVIEW.md), [final bilingual review](review/petersen-stability/paper/REVIEW.md) | [Finite profiles](review/petersen-formal/profile/PROOF.md), [equality check](heritage/PETERSEN_FORMAL_REVIEW.md), [stability proof](review/petersen-stability/proof/PROOF.md) |
| Cut height | [Cut, moments and scalar checks](review/referees/CUT_HEIGHT.md) | [Formal concordance](heritage/PAPER_LEAN_MAP.md), [arithmetic](heritage/cut_audit.py) |
| Three colours | [Reconstruction](review/three/REVIEW.md) | [Formal review](review/three-formal/REVIEW.md), [finite data](heritage/COLOURS_REVIEW.md) |
| Strong paths | [Residuals and equality cases](review/paths/REVIEW.md) | [Proof and coefficient checks](review/paths-formal/REVIEW.md), [independent arithmetic](heritage/check_paths.py) |
| Low density | [Reconstruction](review/density/REVIEW.md), [revisión](review/density/REVISION.es.md) | [Exact checks](review/density/independent.json), [source comparison](review/density/provenance.json), [formal proof](heritage/DENSITY_FORMAL.md) |
| Cyclic square | [Law and separation](review/eight/REVIEW.md), [paper](review/eight-paper/REVIEW.md) | [Independent reader](review/eight/eight.py), [all pivots and margins](review/eight/verified.json) |

The [final stability review](review/petersen-stability/paper/REVIEW.md) supersedes earlier coverage notes on the finite Petersen window. The [finite supplement](hex_extension/verification/SCOPE.md) likewise distinguishes the Lean results added to the degree paper from the claims in the first module inventory.

The [review inputs](heritage/REVIEW_INPUTS.md) include auxiliary tables used to **compare** representations. The formal theorem reads the separately pinned inputs in [data.json](reference/data.json). The review scripts document independent checks and accept the paths or working directories specified in the respective reports. The [reproduction guide](../REPRODUCING.md) gives the supported commands to verify the released mathematics and regenerate the books.
