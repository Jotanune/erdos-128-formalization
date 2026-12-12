# Quota inequalities and exact restriction to the central support

This audit concerns the graph interpretation of specific terms in the
six-program certificate. It treats the 154 direct quotas in the western
program, the six in the central program, the 102 conditional quotas used
in the nine-position expansion, and 23 other central inequalities.
The counts refer to uses in an argument. Several uses share one proof.

## Physical inequalities

Let \(w\) be a real probability weight on a finite simple triangle-free
graph, with zeros allowed. Half energy counts each edge once. Throughout
this check we argue under the contrary hypothesis that every physical
half has energy at least \(b=23/1000\). Roots are ordered independent
draws with replacement. Conditional on their images, read the root mask
of an additional vertex. A table assigns integer profiles to all masks.
Its positive denominator is \(D\). Multiplying the profile entries by
the vertex weight and dividing by \(D\) gives four functions \(P,U,A,Q\).
The finite table check and the graph argument give

\[
 0\le A\le P,\qquad 0\le U,\qquad P+U\le w,\qquad -w\le Q\le w.
\]

Both \(A\) and \(P-A\) are independent. Indeed any two profiles with
positive entries in one of those portions share a root neighbour.
This works for repeated roots. A self-pair gives no edge. Each portion
has mass strictly below one half under the contrary hypothesis.

Use \(h=1/2-\sum P,\ m=\sum U,\ a=\sum A,\ q=\sum Q,\ p=2E(P),\
j=P^\top A_G U,\ k=2E(U)\), where \(A_G\) is the adjacency matrix.
The two endpoint occupations are \(P\) and \(P+U\). Write \(c\) for
twice the energy of an endpoint and \(d\) for twice its mass minus one.
On the light side, filling at constant rate from its complement gives
\(c\ge2b+(\rho-4b)d+2bd^2\). Scaling a heavy endpoint gives
\(c\ge2b+4bd+2bd^2\). Retain either independent portion of mass \(a_0\)
when scaling the rest. The resulting heavy-side estimate implies

\[
   (c-2b)z^2-4bdzy+2bd(1-2a_0)y^2\ge0
\]
for all real \(z,y\). The proof completes the square and never divides
by a possibly vanishing surplus.

There are three cases. If \(h\le0\), both endpoints are heavy. If
\(m\le h\), both are light. Otherwise \(mx=h\) has a solution in
\([0,1]\), and \(P+xU\) is a half. Boundary points may also be assigned
to the middle case with any admissible \(x\). The construction handles
\(m=0\) explicitly. In the middle case one has
\(2b\le p+2xj+x^2k\). The central rules also use

\[
 2b\le p+2xj+\tfrac{16}{27}xh^2,\qquad
 2b\le p+2xj+(2x-1)k+\tfrac{16}{27}(1-x)(m-h)^2.
\]

The additional input in these last two inequalities is
`Selection.Partitions`. For \(j=2,3\) and all sufficiently large
orders \(n\) divisible by \(j\), the ordinary triangle-free graph has
a partition into \(j\) equal classes with total internal edge count at
most \(n^2/(4j^2)\). The weighted consequence used here is proved in
the selection modules. The ordinary statements follow from
[Balogh, Clemen and Lidický, Theorems 1.1 and 1.6](https://arxiv.org/pdf/2203.15764).
The proof in this distribution now supplies them internally through
`L128.Balance.partitions`. The selection report explains precisely
which finite matrix checks in that derivation use compiled evaluation.
The western quota argument needs neither partition input.

## From three chambers to one table

Every scalar multiplier is parsed as a sparse integer polynomial in
\(h,m,a,q,t,p,j,k,x\), where \(t\) is the normalized density coordinate
of the original construction. The endpoint, quota, sign and capacity
tests are multiplied by sums of squares. A two-column test for the
retained portion uses the quadratic form above. The matrix reader forms
the dot products of the columns of the original integral factors.
`Chambers.Products` proves that expansion agrees with the sum of
quadratic expressions in the individual rows. In the middle chamber
only, factors \(mx\) can be replaced by \(h\). An exact polynomial
comparison checks equality to the supplied polynomial in each chamber.
Sorting is an optimization. Cancellation requires equal exponent vectors.

A second check constructs one majorant for the three polynomials.
Positive powers of \(x\) lie in \([0,1]\), while an odd power of a
signed variable is controlled by one factor \(|h|\le1/2\) or
\(|q|\le1\). The signed bounds and zero coefficients outside the middle
case are proved in `Chambers.Envelope`. Clearing denominators by four,
the checker verifies that the majorant equals the supplied two-pair
table. Each step is an implication subject to the explicit comparison
tests, which are discharged separately on the actual inputs.

For each pair feature \(F\) the conditional expectation is its physical
monomial times \(2D^2g\), where \(g\) is 333 or 247 according to the
density band in units of \(1/10000\). For example the crossing feature
uses both ordered products before averaging, so it has monomial \(j\).
The fresh-edge feature uses \(2D^2(10000\,1_{uv\in E}-\ell)\), where
\(\ell\) is the lower endpoint in the same units. It has monomial
\(t=(10000\rho-\ell)/g\). Independence of the two pairs gives the square
of the common factor. For endpoint table values \(X,Y\) and nonnegative
weights \(a,c\), the Bernstein ordinates are \(2aX,cX+aY,2cY\).
Their evaluation is

\[
  2((1-t)a+tc)((1-t)X+tY).
\]

The second factor is the verified table in expectation. Thus the
conditional price is nonnegative, before the root pattern is imposed.
All 102 uses of five-root tables are covered by this argument. The
subsequent change of coordinates, projection and aggregation in the
nine-position proof are separate obligations of that proof.

## Exact coordinates

For four roots the conditional inequalities are transported to the
eight-position law by the complete permutation histogram. Multiplicities
refer to permutations of the eight positions. The transport supplies the
positive factor \(40320\), even on samples where two positions coincide.
Each signed coefficient read from the same packed integer as the rounding
certificate is checked against the integral price divided by an explicitly
positive integer. The central rows use the shorter band ending at
\(157107/500000\). In the coordinate with original upper endpoint
\(3197/10000\) this is \(9607/12350\). The zero second difference of
the three central ordinates is checked before restricting the line.

For 23 further central rows the parent inequalities have support \([59/200,15763/50000]\), with
an upper endpoint beyond the whole central band. Their proof of payment
holds on that entire support. It is necessary here to distinguish this
support from the smaller interval on which the upper program is active.
For every old pair of signed ordinates \(L,R\) and new pair \(X,Y\) the
checker verifies

\[
    gX=10130L,\qquad gY=523L+9607R,
    \qquad g\in\{13169,26338\}.
\]

Both original rates are tested for strict positivity. On the common
interval the old parameter is the new one times \(9607/10130\), so
these identities transport the full price. This does not require the
individual ordinates to have a sign.

## Coverage and trust

| Physical uses | Distinct tables | Matrices | Factor rows | Signed node and host coefficients |
|---|---:|---:|---:|---:|
| 154 western quotas | 154 | 9,548 | 61,323 | 189,420 |
| 6 central quotas | 6 | 384 | 2,254 | 4,920 |
| 102 five-root quotas | 66 | 4,224 | 22,704 | Conditional prices |
| 23 central restrictions | Reuse of 21 operator and 2 ordinary prices | | | 18,860 |

There are 86,281 factor rows across the distinct quota inputs. Counting
repetitions, the 102 conditional uses account for 35,088 rows. The
underlying ticket and evidence inputs are fixed by their SHA-256 digests.
An initial pure-kernel attempt at one matrix check reached the 57-second
stop. The finite matrix and coordinate checks use `native_decide` and
therefore `Lean.ofReduceBool`. The compiled checks rely on the evaluator
and code generator in addition to the Lean kernel. The generic polynomial identities, conditional four-draw
expectations and affine restriction argument use only the standard
foundations. The precomputed histogram and the payment theorems reused
by restriction have their own compiled checks. The accompanying JSON
lists the exact declarations and literal axiom output.

The source and object audit covers 705 project modules. Of 74 quota
modules, 37 invoke compiled reduction, namely 16 finite evidence batches
and 21 four-root coordinate batches. The 18,860 coordinates transferred
from the older upper rows are compared by pure kernel reduction.
For example the recorded lines include

~~~text
'L128.Bound23.Price.Restrict.bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Bound23.Price.Restrict.prices' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'L128.Bound23.Price.Chambers.fifth_valid' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
~~~

The bilinear grid was initially expensive. Grouping by the feature of
the second pair gives an extensionally equal calculation, proved in
`Chambers.Rapid.quick_eq`. On one eight-row batch this reduced wall
time from about 51 to 21 seconds with no change to the original entries.

## Reproduction

From the distribution root replay `Chambers.Profiles`,
`Chambers.Result` and `Chambers.Native` through the supplied build
driver. Run `python -B verify_chambers.py --formal path/to/formal` on
the resulting object and receipt directories. The script rehashes the
transitive project modules, verifies the recorded output, checks the
binary dimensions and recounts the table uses and prices. Rebuilding
is essential for an independent formal check. Object digests and timings
describe a particular run. The source closure keys omit run-specific
timings. The formal bound also needs every other price family, the
density coverage theorem and the final negative sum.

