# Scientific changes in version 2.0.0

This edition compares the work available on 12 December 2026 with the [last public source tree](https://github.com/Jotanune/erdos-128-formalization/tree/c8c8bae64600a4570eacdd2c6cd82734b8b7e3d6). See the [previous records](../PUBLICATION_STATUS.md) for publication dates. The [inventory](heritage/INVENTORY.md) distinguishes new material from earlier work which had remained outside the public papers.

## Universal theorem

The [earlier release](https://doi.org/10.5281/zenodo.24835233) gave $477/20000$ by written mathematics and exact computation. Lean verified the signs on tables for 33 programs. Identifying the tables with the inequalities valid on physical graphs remained an obligation. The [new paper](documents/bound/en/bound_en.pdf) proves $\beta<23/1000$. This improves the constant in the previous release by $17/20000$. It leaves a gap of $3/1000$ to the conjectured constant.

The [new formal theorem](formal/src/Bound23/Final.lean) starts at the graph, treats real probability weights and produces a half of exactly the required mass. The proof uses six programs. It verifies all terms, including the reduction of graph expectations to tabulated coefficients under independent sampling with replacement. It proves the two balanced partition estimates required in the argument. As a result the previous bound follows by monotonicity. The archived 33 programs retain their original formal status.

The [selection paper](documents/fixed_mass/en/fixed_mass_en.pdf) isolates the sharp constant for a separate problem. Relative to the scale $h^3/(2M)$, the expected cost coefficient drops from $5/8$ to $16/27$. The latter matches the one-edge obstruction in [qper74's argument](https://github.com/qper74/erdos-128-sparse-halves/blob/dc4c689fb9a9efa390d7d7d37356c3515521cbc4/problems/erdos-128/cut_profiles.md#L57-L88).

## The structural papers

* [The degree threshold](documents/third/en/third_en.pdf) includes the endpoint $1/3$, equality at the balanced pentagon and a qualitative window in the mean deficit. Its graphon proof has measure-theoretic inputs. The result with hypothesis $\delta>n/3$ by Bispo, Mendonça and Mota is compared in the [literature notes](../RELATED_WORK.md).
* [The bipartisation profile](documents/petersen_profile/en/petersen_profile_en.pdf) determines the finite supremum at internal cost at most $I$ for $0\le I\le 3/100$. It identifies the Petersen endpoint and proves quantitative stability.
* [The cut paper](documents/cut_height/en/cut_height_en.pdf) gives a sufficient condition for $1/50$ using a third-order statistic at a maximum cut. In particular its height may be as large as $201/4000$, with an improvement to $1377/25000$ when the ordered density is at least $1243/5000$.
* [The three-colour paper](documents/three_colours/en/three_colours_en.pdf) treats fractional edge intensities as well as deterministic edges, including zero vertex weights. It quantifies the comparison with the public three-colour calculation of 10 December.
* [The path paper](documents/paths/en/paths_en.pdf) treats the induced path extension ratio directly. It also gives a four-cycle inequality with equality at three densities. These results have different hypotheses from the spectral estimates in the first edition.

* [The low-density theorem](documents/density/en/density_en.pdf) gives $\rho>(7751/800)b$ if $\beta\ge b\ge1/50$, including real edge intensities. It combines a profile for heavier subweights with 334 inequalities for complementary selections. In particular $7751/80000$ is a sufficient upper bound on $e(G)/n^2$ for the strict sparse-half conclusion.
* [The cyclic square](documents/eight/en/eight_en.pdf) distinguishes dissociation and common-root positivity on eight vertices from infinite exchangeability. The witness has positive probability on every triangle-free type of order eight. An exact separation survives perturbations in a 351-dimensional affine section.

The full statements, proof boundaries, paired translations and article-specific citations are in the [index](ARTICLES.md). The [addendum to the first four papers](heritage/PRIOR_ARTICLES.md) records which parts have been superseded. Earlier manuscripts have not been silently edited.

## Verification and exclusions

The [review index](REVIEWS.md) identifies the checks on physical inequalities, rounding and the formal statements. In particular it records two ways to obtain invalid finite tests by changing a zero-mass convention or substituting a restricted endpoint for the original anchor. The distribution contains the corrected interpretation and negative controls. The computational proof uses Lean's compiled evaluation for specified finite checks.

The proposed improvement to $229/10000$ still has an unresolved density interval. An interval marked closed in a data file can describe its endpoints without excluding the interval. No such result is used in the theorem. No assertion of the full $1/50$ conjecture is made.
