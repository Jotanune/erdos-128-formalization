# Projecting nine and ten positions, with four-site reserves

This internal mathematical review covers the 129 occurrences certified by
`L128.Bound23.Price.Projection.prices`. The formal theorem applies to each of
the specified programs on its support interval. It uses a finite simple
triangle-free graph with a nonnegative real probability vector. Its contradiction
hypothesis is that no physical half has unordered energy below \(23/1000\).
It proves nonnegativity of each selected contribution, even when the program
has a smaller active interval. The fixed-mass partition hypothesis is explicit
at this interface and is proved separately in `L128.Balance.partitions`. The
lemma neither assumes a sign for a row nor requires a positive minimum weight.
The other rows, final cancellation and coverage of the density axis are separate
steps of the universal proof.

## Result

I obtain the same 129 contributions and accept this portion of the proof.
The 5, 81, 17, 13 and 13 occurrences in the first five programs, respectively,
account for all 141,040 signed primitive entries. The sixth has none in this
family. I checked the exact multiplier against its original rational record, the
common positive normalization, the signs of the packed integers, and the
directed integer ceiling used at the final scale. Ceiling increases a price
pointwise since its host mass and the Bernstein functions are nonnegative.
Signed intermediate products require checking the lifted polynomial before
that last step.

| Construction | Occurrences | Primitive entries |
|---|---:|---:|
| Fixed five-root squares on nine positions | 40 | 41,000 |
| Affine and joint odd projections | 21 | 22,960 |
| Quadratic mixtures on nine positions | 5 | 4,100 |
| Ten-position projections | 3 | 3,280 |
| Reserve policies | 60 | 69,700 |

## From samples to tables

A position means an independent sample, so two positions may select the
same vertex. Conditional on the roots, the two wings are independent before
an additional edge bit is examined. A product representing two copies of
a flag is obtained by summing the unused cross edges. The internal bit of each
wing remains attached to it. With one free position on each side, a term
that tests the edge between them must retain this bit. Signed deletion
identities use a pair of fresh positions. This gives density \(\rho\) for the
ordered edge event, with no factor of \(1/2\). These identities hold in
expectation. In particular, in the odd joint row the coefficients after
substitution of a marginal are not separately asserted to be positive.
The Bernstein cancellation uses
\((m-j)(\rho-l)B_j+(j+1)(\rho-h)B_{j+1}=0\), including the endpoints.

I checked the 107, 410, 1,897 and 12,172 host representatives through order
ten. At orders nine and ten, 10 and 166 pairs respectively required an
explicit isomorphism test beyond the preliminary invariant. Every one of
the 104,960 and 971,264 extension entries has either a triangle witness or
a working relabelling. The 24,149 and 163,707 valid extensions give the
advertised coverage. I also reconstructed the actual deletion isomorphisms
and multiplicities rather than relying on a host hash. An ordered deletion
of two vertices has both orientations even if the remaining graph has
automorphisms.

For order nine with five roots there are 378 unordered splits per host.
At order ten there are 2,100 with four roots and 630 with six. Direct
relabelling gives the same Gram entries and projections. Across all factor
tables, 1,827 of 2,982 block slots are active. Direct dot products of the
3,163,038 supplied entries required 356,323,352 scalar products for
10,386,153 cells. For the five fixed vectors, the smallest slack in the
integer test with deletion multiplier 42 is respectively 321, 78, 189, 354
and 176. The three minima of the joint odd row are 321120, 161280 and
212096 in units of \(1/9!\). The minima in the two ten-position tests are
1825920 and 635904. Here the factor 80640 is \(2\cdot8!\), since the
implementation sums over unordered deleted pairs.

I decoded all 994,481 representative packets from 7,048,266 assignments.
An assignment was counted only after comparing each inspected edge of the
relabelled template with that of the host. The 65,197 root automorphisms
were checked by incidence. There are 5,425,579 transports for 31,221 keys.
The 85 charge tables contain 10,864,085 cells. Summing 82,917,720 terms gives
202,345 host totals. A second calculation from the archived tariffs used
32,420,763 active transports.

## Purchases, signs and adverse tests

For the seven-root rules on nine positions and the eight-root rules on ten
positions, I evaluated the light-side expression. The formal table uses
the heavy-side expression. With the notation of the article their difference
after multiplication by \(4z\) vanishes by
\(Q=F-J+(k-\xi)D\). The soft upper bound satisfies
\[
 J-U(\rho-4b)=(h-l)\big((v-u)_+t(1-t)+(u-v)_+(t-\tau)^2\big).
\]
Its direction is useful on \(D\le0\). The other side uses the heavy estimate
on \(D\ge0\), and the two agree on the boundary. This checks 1,491 occurrences
on nine positions and 193 plus 248 on ten. For the 102 remaining inner
purchases on five roots, the counts in the three contributing records are
25, 48 and 29. Their product in the quadratic Bernstein basis is
\((2aA,cA+aC,2cC)\), with the mixed coefficient attached to \(2t(1-t)\).

Among the 9,485 quadratic residuals, 480 have a negative middle coefficient.
For these, both endpoints are positive and \(B^2<AC\). Requiring all three
coefficients to be positive would incorrectly reject valid certificates.
The coordinate \((10000\rho-2950)/247\) belongs to the full interval ending
at \(0.3197\). The actual upper endpoint \(0.314214\) gives \(739/950\)
in that coordinate. Deliberately substituting the shorter upper endpoint
inside the light-side anchor, while keeping the rest of the certificate
fixed, produces 4,183 negative residuals. The correct order first evaluates
the full-interval law and then restricts the resulting polynomial.

For the 44 reserve policies I expanded each branch in an independent
multivariate polynomial ring. Both orientations are required. The expansion
checks 3,034 feasible forms and 19,168 linear combinations, with 42,238
nonzero monomials. The envelope must dominate the chosen orientation even
when a signed coordinate changes sign. In that case the absolute-difference
bound is taken after removing the bounded signed factors. Every root
embedding was counted by choosing a four-set, an isomorphism and one of three
pairings of its complement. The eight orientations of a pairing give the
multiplicity. A preliminary check on my reader incorrectly summed over
fixed labelled templates without their orbit sizes. Weighting each count
by \(24/|\operatorname{Aut}(H)|\) restores \(8!\) on every host and leaves
the actual per-template sums unchanged. This check is retained. The 36,080
endpoint entries reproduce all 60 occurrences on their respective supports.
For the cubic lifting, the reserve comparison has 98,400 exact entries and
the other interpolated prices have 41,820 exact entries and 5,740 upward
adjustments. For the fixed rows the comparison gives 24,619 exact entries
and 16,381 upward adjustments.

## Formal audit and reproduction

The dependency key for `Projection.Main` is
`684df56c0063b272f7e73dcbfff1a1f58f64adc659334764f4f13bfdbd33bf2d`.
The check covered 2,071 modules, including 1,539 in this group, and 1,114
input files from this group. The compiler was Lean 4.21.0. Compiled finite
checks occur in 973 of these sources and another 47 imports. The trusted
computation therefore includes compiled evaluation. The terminal report is

```text
'L128.Bound23.Price.Projection.prices' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
```

Use Python 3.11 or later with assertions enabled. Keep the six readers and
`verify_bridges.py` together. Set `FORMAL` to the formal project root,
`SUPP` to the directory containing `prices.json.gz`, and `ZIP` to the exact
certificate archive. For the last check, first build the modules and their
receipts using the distribution's pinned environment.

```sh
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
python -I -S -B verify_projection_laws.py --formal "$FORMAL"
python -I -S -B verify_projection_grams.py --formal "$FORMAL"
python -I -S -B verify_projection_orbits.py --formal "$FORMAL"
python -I -S -B verify_projection_tariffs.py --formal "$FORMAL" --archive "$ZIP"
python -I -S -B verify_projection_prices.py --formal "$FORMAL" --archive "$ZIP" --supplement "$SUPP"
python -I -S -B verify_projection_reserve.py --formal "$FORMAL" --archive "$ZIP" --supplement "$SUPP"
python -I -S -B verify_bridges.py --formal "$FORMAL" Projection.Main
```

The corresponding JSON files carry the prefix `PROJECTION_`. These checks
are independent calculations within the project, without external peer
review. They certify this selection of rows for the stated programs. They
do not by themselves establish the remaining rows or any threshold stronger
than the one in the article.
