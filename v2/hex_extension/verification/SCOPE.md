# Mathematical scope and trust boundary

The namespace below is `SparseHalfSuite.Graphon.Third`. Every finite weight vector is nonnegative with total mass one. An admissible half has mass exactly \(1/2\) and lies between zero and the weight vector coordinatewise. The energy is one half of the sum over ordered pairs. This counts each undirected edge once.

## What the proof adds

| Declaration | Input and conclusion |
|---|---|
| `Arc.ordinary` | Even nonempty finite order, arbitrary map to \(\Gamma_i\), \(i\ge1\). The complete pullback has a set of exactly half the vertices with normalized energy at most \(1/50\). |
| `weighted_vega` | Finite Vega target with positive retained classes, either optional deletion allowed and degree at least \(1/3\) at occupied sites. The half energy is strictly below \(1/50\). |
| `small_hexagon` | The final finite hexagon case with a single active opposite pair and the positive loss range of the paper. Its energy is strictly below \(1/50\). |
| `finite_reduction` | On a maximal finite triangle-free graph with positive probability weights, minimum weighted degree at least \(1/3\) and half energy at least \(1/50\), the four list tests all hold or a proper three-colouring exists. |
| `Finite.four_bound` | Under the finite graph classification, maximal graphs satisfying the four list tests with positive probability weights and the non-strict degree floor have half energy at most \(1/50\). |
| `Finite.strict_degree` | Under the same classification, a finite triangle-free graph whose weighted degrees on the positive support exceed \(1/3\) has half energy at most \(1/50\). |
| `Finite.to_three` | Under the same classification, any violation at degree at least \(1/3\) gives a maximal triangle-free three-colourable violation on the positive support failing a list test. |
| `Sweep.consecutive` | For ordered nonnegative masses in three cyclic rows satisfying `Sweep.Admissible`, every positive tolerance admits an explicit interval-shaped selection of mass \(1/2\) with cost at most \(1/50\) plus the tolerance. |
| `Sweep.enough` | For unit total mass, the bound \(u+P\le1/5\) of Section 3 implies the paid-score inequality used in `Sweep.Admissible`. |

In `Arc.ordinary` the image labels are sorted with ties retained. Each nonedge between distinct positions contributes exactly once to the short forward count, including coincident images. The \(n\) diagonal contributions must also be retained. The centered partial sums allow a cyclic start with all prefix means at least the global mean. If a degree reaches \(2n/5\), the independent neighbourhood and the finite completion proof from the base collection settle the case. This gives a direct proof of the instance of Bedenknecht, Mota, Reiher and Schacht used by the paper. The former `Crown.weighted_vega` explicitly takes `Crown.OrdinaryAndrasfai`. The new `weighted_vega` passes the proved term `Arc.ordinary` and takes no such assumption.

The small-loss proof orders the three colours in the core by a real potential and a tie rule. It sends the ordered core into an Andrásfai graph. It then maps the original vertices to the core, six outer classes and two centres, checking incidence domination, all required positivity and the degree floor. The sum of the centre masses is the actual loss. Its upper bound \(7/150<1/18\) permits the strict small-centre inequality. These deductions remove the third alternative of the earlier finite reduction.

The classification premise `Finite.StrongBT` is the forward implication of Łuczak, Polcyn and Reiher, [*Strong Brandt–Thomassé theorems*](https://doi.org/10.1002/jgt.70117), [Theorem 1.2 in the arXiv numbering](https://arxiv.org/abs/2406.10745). It concerns a finite nonempty maximal triangle-free graph. For every \(1\le m\le4\) and every list of \(3m\) positions, repetitions allowed, some vertex must see more than \(m\) occurrences. The conclusion describes the graph as a complete pullback of a finite Andrásfai or Vega graph, allowing precisely the optional omissions in the Vega definition. The premise contains no weights or sparse-half conclusion. The reflection \(j\mapsto2i-1-j\bmod(3i-1)\) transports the conventional optional deletion to the first red vertex. The formalized edge extension and support restriction handle zero weights without imposing a degree condition there.

The finite ordered-array proof uses two losses from a single prefix potential. For a terminal prefix in the second row, a common positive rank cannot be partially cut at both ends because the extended endpoint mass is strictly below a half. For a terminal prefix in the third row, the full middle row permits the next offset. The positive tolerance permits use of an infimum without continuity at the jumps. The declaration concerns precisely these arrays. The structural proof producing a suitable ordered sample from a three-colouring and the passage to the graphon limit remain in the manuscript. This package does not claim a complete Lean derivation of the non-strict endpoint, equality classification or deficit theorem.

## Verification

The 35 local modules import the original base without changing its modules or their dependency statements. All 153 local theorem reports use subsets of the three standard Lean foundations `propext`, `Classical.choice` and `Quot.sound`. This includes the nine repeated terminal checks. No report for a local theorem contains `Lean.ofReduceBool`. Some other declarations imported through the base do use compiled evaluation. The base inventory remains authoritative for those distinct declarations. Explicit parameters, including the graph classification, are visible in the displayed types and are not items in Lean's axiom list.

The original base documentation describes the proof at that earlier boundary. In particular its note about an external Andrásfai premise continues to describe the base declaration exactly. The new proof discharges that premise by composition. The complete compiler transcript for the nine interfaces is in [ThirdAddendum.txt](ThirdAddendum.txt).
