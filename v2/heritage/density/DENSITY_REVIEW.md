# Independent reconstruction of the low-density bound

## Scope and verdict

This internal review accepts the mathematical proof with the corrected
integer certificate. For a finite symmetric intensity matrix with zero
diagonal, entries in the unit interval and triangle-free support, any
nonnegative probability weight satisfies
\[
  \beta\ge b\ge1/50 \quad\Longrightarrow\quad
  \rho>(7751/800)b .
\]
Edges are counted once in a half and twice in the density. The proof
is strict at \(\rho=7751/40000\) for the conjectured threshold. For an
ordinary graph this means \(e(G)/n^2\le7751/80000\). No assumption is
made on parity, positive minimum degree, a distinguished cut, proper
colouring, a minimal counterexample, or the absence of zero weights.
The zero-order graph is excluded from the strict integer statement.

This review concerns the pre-existing mathematical argument and all
data used in it. The manuscripts were subsequently written by the same
internal reviewer. Their separate editorial and mathematical review
and the Lean compilation records have different roles.

## Physical proof

I checked the first contact in the compact set of real subweights.
An adjacency row multiplied by the current capacities is itself a
subweight because each intensity lies in \([0,1]\). Its support is
independent. Deleting any part of the row therefore has no quadratic
cost term. Transposing incidences uses symmetry and does not square
a single fractional adjacency. In the proof for small excess mass, the
strict inequality for short rows requires some positive short degree.
This follows from the positive lower bound on their mean incoming
excess. In the long range, positivity of the second derivative is
required along the segment between \(x\) and \(d\), even when
\(k-d\) is outside the nominal range of the cubic. The bound
\(d<1/2\) and \(2+2v-3c>0\) give it on that whole segment. When the
assumption on halves is weak, the scaled profile can be used uniformly
since the five polynomial tests and the downward jump have strict
margins on compact sets.

The quota law is applied to the simple support graph and only to the
heavier of the two complementary subweights. At excess parameter \(y\),
mass \(M=(1+y)/2\) and quota \(y/2\), the internal cost is bounded
by \(8(y/2)^3/(27M)=2y^3/(27(1+y))\). Multiplication by \(2(1+y)\)
gives the debit \(4y^3/27\). Substituting \(5/16\) for \(8/27\) would
change this tariff. The cross term uses the original intensities and
the specified marginals, not an upper estimate from the support graph.

For every set of root images and internal coin values, the decision
at a physical site is the average over the signature coins for that
site. Separate pairs of sampled positions use independent coins even
when they have the same pair of images. Consequently products of means
do have the two- and four-free-position representations used in the
proof. A four-root decision can vary according to \(2QP/(Q^2+P^2)\).
The test vanishes when both forms vanish. The quadratic majorant has
nonnegative expectation before the estimate is applied, although its
integrand can be negative at a particular pair. The sign of either
direction vector is arbitrary. No probability-zero event is divided
out, including in the normalization of a row over the complete host
catalogue.

## Independent finite calculations

The new readers in the article supplements were written separately
from the generating and previous verification programs. They use
the standard Python library and no solver. They rebuild all hosts
by adjoining every independent neighbourhood with no degree filter.
They compute the Gram basis by enumerating labelled extensions and
charge every root injection with its actual prescribed root graph.
They differentiate the local quadratic explicitly and construct the
affine and quadratic terms with integer products. Both orders of
every free pair are accounted for. The profile signs are checked after
expanding the rational expressions as bivariate polynomials. Adaptive
subdivision uses Bernstein coordinates on each closed interval.

| Check | Result |
|---|---:|
| Positive profile cells | 44 |
| Prices and terminal cells | 334 and 5,693 |
| Density restrictions | 76 |
| Six-root, scalar four-root, adaptive four-root | 717, 1,153, 419 |
| Root injections with the prescribed labels | 410,460 |
| Ordered splits before within-block multiplicity | 1,976,832 |
| Gram blocks and columns | 48 and 1,690 |
| Gram entries and scalar multiplications | 98,068 and 9,547,462 |
| Rejected false prices and malformed choices | 4 and 18 |
| Terms per host and hosts | 2,413 and 410 |

For the coarse ceiling there are 370,804 exact and 618,526 upward
roundings. On the finer scale the counts are 371,286 and 618,044.
All 410 totals at both scales agree with the archived integers.
The maxima are \(-419607095236/10^{18}\) and
\(-419607095666135867247439/10^{30}\), both at zero-based index 402.
The first, rejected proposal had a positive empty-host total of
\(4981761850967/10^{18}\). The only changed multiplier adds
\(5\cdot10^{10}(25m_H-4n_H)\) in coarse units. The recomputation uses
the corrected multiplier from the start. Undoing just this change
recovers the unique violated sign.

The four-root example is a separation of inequalities on an exchangeable
law at a fixed price and base choice. Reverse-order Schur elimination
has sixteen positive pivots and the variable decision has negative
expectation. The example is not asserted to be graph-realizable and
does not separate against other base choices or all other inequalities.

## Reproduction and provenance

From either article's `anc` directory run

```sh
python -I -S -B check_density.py
```

The result, serialized with LF endings and a final newline, has SHA-256
`f6d8519eb361c5f88b06c16da86f6c13be9173c73863f01c2d623d679ac6325a`.
The public witness `density7751.json.gz` has SHA-256
`4118a381811a7cce8998cbb812c7b59d4a25dda884f11e2ecdd374d3d3a20567`.
It retains the original threshold parameters, decisions, factors,
weights and coarse totals unchanged. It adds the six-root indexing
permutation and omits the numerical solver metadata. The corresponding
archival digest before this selection was
`b89bda2e74b6b228bb0820df5956e48f6ace7bc7b15c49dd3a35ccdae48edc0f`.
The independent test law `separation.json` has SHA-256
`3757f5613ce0345c00f2d6e7ed3e4292290c90f75f73f69a1078da56b6ad6357`.
No third-party source files or previous project readers are required
to reproduce these calculations.
