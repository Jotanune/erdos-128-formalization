# One-third degree threshold — updated internal assessment

This addendum gives the disposition for the revised bilingual preprint.
The earlier reviews are retained against the sources they actually
checked. The current formal scope below supersedes the earlier account
of the even-order input, the small positive loss case and the finite
ordered calculation.

| Edition | Component | SHA-256 |
|---|---|---|
| EN | third_en.tex | 908ddb39fd24ddd066fc9dc35173a958dda9da73ee2622f97e142927e6f8fee5 |
| EN | references.bib | a0d577598125316bb5b7c128ea0c6eef7b731e7d4c3f8d080043a2bc38496d5d |
| EN | anc/check.py | b9c3a3170e5dcade1c602a4b3153d155cd3b9dccbb43c652e804f11d64f7198c |
| EN | anc/half-tetrahedra.json | 1db1525514fc618afe48151ec8ac97a7285799a4949739f4449285af7eaf14c9 |
| EN | anc/occurrence-tables.json | 59cdf006777f61e449fc4815903a396c2f89ac2c3b962d7baa5e5476ec3edbb0 |
| EN | anc/second-patterns.json | 29a3c83b994314478752a80ebb540a388aaa672e277b8fa6cac0d442ad309be0 |
| EN | third_en.pdf | 378a2b96a87045ee8f305ed5227c6c99995c6da99bab1e95897bf91d75c1f997 |
| ES | third_es.tex | e0ddbe76aa84d68d6d234bdf414ba8e137512583263920acba169c29307cd4cc |
| ES | references.bib | a0d577598125316bb5b7c128ea0c6eef7b731e7d4c3f8d080043a2bc38496d5d |
| ES | anc/check.py | b9c3a3170e5dcade1c602a4b3153d155cd3b9dccbb43c652e804f11d64f7198c |
| ES | anc/half-tetrahedra.json | 1db1525514fc618afe48151ec8ac97a7285799a4949739f4449285af7eaf14c9 |
| ES | anc/occurrence-tables.json | 59cdf006777f61e449fc4815903a396c2f89ac2c3b962d7baa5e5476ec3edbb0 |
| ES | anc/second-patterns.json | 29a3c83b994314478752a80ebb540a388aaa672e277b8fa6cac0d442ad309be0 |
| ES | third_es.pdf | 94f5e87caad63d8b63f69e3f1ecee0fcfa971ae54af064761f9e6536453b8bba |

The two versions have 197 matching structural elements, 34 labels,
41 displayed formulas and 22 citation occurrences. The second prefix
expansion has an extra sentence-ending period in Spanish. We checked
that difference explicitly. The bibliography and ancillary hashes agree
with the preceding review. The changes to Spanish headings and captions
leave the statements unchanged.

## Finite prefixes

The directed form T satisfies T(A,B)+T(B,A)=|A||B|, including when a
column has mass in two rows. The coefficient one half on the diagonal
is essential. At a prefix p the contribution T(A−Ap,Bp) has only
diagonal terms, amounting to L. The same applies with the two rows
reversed. The three full-prefix scores sum to 1/5−u−P, using total mass
one. This suffices for the three offsets, with equality in the first
two differences.

I expanded both displayed costs independently. Write a=|A′| and
b=|Bq| in the first case. On subtracting T(A′,Bq), the remaining
coefficient is (1/2−a−b)m and vanishes. A positive overlap with
p_j>0 and q_j<1 would violate the assumed bound on the sum of the
suffix and prefix masses. Consequently the newly charged columns pay
twice the diagonal loss by q_j(1−q_j)≤1/4. In the second case put
b=|Bq| and c=|Cq|. After subtracting T(A′,B)+T(B,Cq) the expression
reduces to a c by a+|B|+c=1/2, just the claimed upper bound on the
third term. Comparing the selected potential with the indicated
competitor proves the two estimates up to the arbitrary positive
error. No attainment of the discontinuous minimum is required.
The finite prefix result begins with the row hypotheses. The geometric
construction of these arrays and the passage to the limit are written
arguments.

## Circular count and reduced cases

In the completed even-order graph, each coincident pair of images
contributes one forward nonedge. The earlier index counts the later
one. In the reverse direction the cyclic lift adds the full period.
Along with the diagonal this gives the precise average (n+1)/2−e(H)/n.
A degree at least 2n/5 is handled by completion. Below that threshold
the average exceeds 3n/10+1/2. For the chosen cyclic origin, summing
the forward bounds over the first d positions gives
d n/2−d(d−1)/2−d q, strictly below n d/5−d²/2 if d>0. The case d=0
costs zero. Reflection sends the optional deleted site 2i−1 to zero,
exchanges the red and blue intervals in reverse order and preserves
the green interval. This is compatible with the pole exchange.

The finite Vega argument now obtains its even-order input from
Arc.ordinary and then transfers to real weights. The last positive
loss case is covered by small_hexagon, using the specified last-case
data. For a finite maximal triangle-free graph with positive probability
weights, minimum weighted degree at least 1/3 and minimum half cost at
least 1/50, finite_reduction concludes that the four-occurrence property
holds or that the graph has a proper three-colouring. Under the explicit
unweighted structural classification Finite.StrongBT, the strict-degree
theorem applies to an arbitrary finite probability weight after
restriction to its positive support. The strict degree condition is
imposed there. At equality of the degree threshold, to_three reduces a
strict violation to a maximal graph on that support which is
three-colourable and fails the four-occurrence property.

The extension closes several previously written steps in the finite
argument. The full endpoint theorem, graphon classification and
mean-deficit window retain written dependencies. None is claimed here
as an unconditional complete Lean result.

## Formal evidence

The extension manifest has SHA-256 fd75f9df9b7857bc5f83578e3d612dc5dcca553b1367d788bdc7360ef47742d1. The audit matched
the 601 base input records and 35 additional modules against the
source, import keys and object hashes, including the 35 cold-run
receipts. Of the 636 available modules, 636 are reachable
from the additional entry point. The companion JSON keeps the nine
new statement readbacks, definitions of the structural and row
hypotheses and all new axiom queries. The nine queries below are
literal. A bibliography-based hypothesis can appear in the type of
a theorem without introducing a nonstandard axiom.


~~~text
'SparseHalfSuite.Graphon.Third.Arc.ordinary' depends on axioms: [propext, Classical.choice, Quot.sound]
'SparseHalfSuite.Graphon.Third.weighted_vega' depends on axioms: [propext, Classical.choice, Quot.sound]
'SparseHalfSuite.Graphon.Third.small_hexagon' depends on axioms: [propext, Classical.choice, Quot.sound]
'SparseHalfSuite.Graphon.Third.finite_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'SparseHalfSuite.Graphon.Third.Finite.four_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SparseHalfSuite.Graphon.Third.Finite.strict_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'SparseHalfSuite.Graphon.Third.Finite.to_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'SparseHalfSuite.Graphon.Third.Sweep.consecutive' depends on axioms: [propext, Classical.choice, Quot.sound]
'SparseHalfSuite.Graphon.Third.Sweep.enough' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~
