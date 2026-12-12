# Formal scope of four manuscripts

The register distinguishes Lean statements (A) from written proofs (B). For finite results, the scope column specifies whether zero weights are included or removed by a separate argument. The foundational axioms are propext, Classical.choice and Quot.sound. The three-colour calculation also uses Lean.ofReduceBool for finite checks. The axiom lines below distinguish the two trust bases. This is an internal audit.

## Maximum cuts and sparse halves

| Source label | Class | Claim | Lean declarations | Scope |
|---|---|---|---|---|
| `th:height` | A | h > 201/4000, and h > 1377/25000 if ρ ≥ 1243/5000, for every oriented maximum cut in a strict counterexample | `L128.primary_floor`, `L128.high_floor`, `L128.low_height_halves` | Finite positive normalized weights. Zero sites can first be deleted and the half extended by zero. No external maximum-cut bound. |
| `eq:paid` | A | h > 4973/100000 + (C−2j)/125 | `L128.paid_floor` | Same hypotheses as the first assertion. StrictCE means every physical half has cost strictly above 1/50. |
| `lem:completion` | A | Completion of an independent set of mass from 3/8 to 1/2 | `Erdos128.independent_completion` | The polynomial branch of completionPsi used here follows the weighted form of Razborov’s argument. |
| `lem:cap` | A | Cancellation lemma for an actual maximum cut | `L128.MaxCut.cancel_bound` | The arbitrary constant c and the pointwise upper degree bound are explicit. No strict counterexample hypothesis. |
| `lem:internal` | A | Pointwise estimate and integrated lower bound using the internal energies | `L128.R609.point`, `L128.R609.XX`, `L128.MaxCut.internal_lt`, `L128.MaxCut.profile` | For the oriented cut, the internal degree bound gives 10j ≤ y. The resulting profile is derived from the graph and its maximum cut. |
| `eq:A, eq:P` | A | Scalar inequalities in the elimination step | `L128.MaxCut.primary_budget`, `L128.Primary.Profile.first`, `L128.Primary.Profile.second`, `L128.Primary.Profile.general`, `L128.Primary.Profile.upper` | Equivalent scalar forms are verified. The Bernstein table in the paper is checked independently in the rational script. |
| `prop:surplus` | A | Single-vertex switch, strict surplus and the estimate from ordered four-cycles | `L128.MaxCut.atom550`, `L128.MaxCut.gap550`, `L128.MaxCut.strict_cross`, `L128.Cycles.spectral_total` | The single-vertex assertions use positive weights. Interchanging the cut sides gives the second strict inequality. The cycle inequality permits nonnegative weights. |
| `app:raz` | A | Sparse half when ρ ≤ (33−√161)/116 | `L128.sparse_halves` | Formal weighted result with nonnegative weights. The exact numerical coefficient charts are independently reconstructed. |

## The bipartisation profile and Petersen stability

| Source label | Class | Claim | Lean declarations | Scope |
|---|---|---|---|---|
| `lem:completion, e:remove` | A/B | Independent completion and restoring the deleted cut | `Erdos128.independent_completion`, `Erdos128.deleted_cut_completion` | A for finite simple graphs with real probability weights. B for arbitrary triangle-free kernels, by the separate analytic proof on the product space. |
| `t:profile` | A/B | sup β = (√(1+32I)−1)/8−I for i≤I≤3/100, with equality at the endpoint only for balanced Petersen | `L128.PetersenCurve.finite_profile`, `L128.PetersenCurve.Examples.rational`, `L128.PetersenCurve.finite_endpoint`, `L128.PetersenCurve.balanced_values`, `L128.PetersenCurve.identification`, `L128.PetersenCurve.finite_petersen`, `SparseHalfSuite.FiniteCheck.Petersen.exact_half` | The finite supremum and the rational constructions are formal. The uniform Petersen example is rechecked in the older development. The endpoint classification in both directions is formal for finite probability weights. The extension to graphons is written. |
| `t:extension, p:forced` | A/B | i≤(1−r)(1/2−r)/2 implies β≤r(1/2−r)/2 for (√17−1)/8≤r≤1/2, strictly below 2/5 | `L128.PetersenCurve.upper`, `L128.PetersenCurve.extension_upper`, `L128.PetersenCurve.rigidity`, `L128.PetersenCurve.tight`, `L128.PetersenCurve.Tight.dot_cap`, `L128.PetersenCurve.finite_extension` | Real weights on finite simple graphs, including zeros. The strict range means r < 2/5. The measurable extension appears separately in the proof. |
| `l:tangent` | A/B | Common trace tangent for both side and mixed cut cost | `L128.PetersenCurve.tangent` | The cut and trace calculations are formal for finite weighted graphs. The integration over a kernel is written. |
| `p:local, l:star` | B | Local classes, common stars and the estimate for all 0≤λ≤1/4 | Written proof | The manuscript treats arbitrary kernels. The finite proof uses fractional starting classes. It only needs a star when i≤3/100, since otherwise the estimate at λ=0 is sufficient. The separate script checks the 1,024 binary colourings and sixty trial halves. |
| `t:window, e:window, e:lambda` | A/B | For η=2·10⁻¹⁴ and i≤3/100+η, β≤1/50−min(η,d₁/6000). Equality at 1/50 is equivalent to the balanced Petersen model. The λ estimate holds on either stipulated domain. | `L128.PetersenStability.finite_lambda`, `L128.PetersenStability.finite_window`, `L128.PetersenStability.finite_equality` | A for finite simple triangle-free graphs with real probability weights. The λ estimate requires (i≤3/100+η and β≥1/50−η) or just d₁≤10⁻⁸. Ordered edit distance includes fractional couplings. B for arbitrary triangle-free kernels and fractional edge intensities. |

## Three-colourable graphs and common quantile choices

| Source label | Class | Claim | Lean declarations | Scope |
|---|---|---|---|---|
| `lem:completion` | A | Independent completion for a colour class | `Erdos128.independent_completion`, `L128.Colours.independent_cap` | Applied to simple support. The independent set cap for real intensities is then obtained by monotonicity. |
| `l:spread, l:quantile` | A | Class mass and a common quantile selector under the assumed lower bound on every physical half | `L128.Colours.spread`, `L128.Colours.quantile`, `L128.Colours.profile` | Finite weights. Includes both choices at a tie, the case of insufficient mass, and relabelling for every permutation of the colours. |
| `p:elimination` | A/B | Conversion of the six-position and five-position tests into the strict lower bound on density | `L128.Colours.paid_expense`, `L128.Colours.collect_exact`, `L128.Colours.testView_sound`, `L128.Colours.impossible`, `L128.Colours.criterion` | The general separate-maxima rule is written. Lean uses one maximum per starting position across deletions at the target threshold. It proves sufficiency from physical expectations. |
| `l:finite` | A/B | Terminal minima 303533717544320122647/1250000000000000000000 and 75923191985862962907/312500000000000000000 | `L128.Colours.Data.admissible`, `L128.Colours.Data.terminal` | The exact reader evaluates both tables on 307 classes. Lean checks strict negativity on all classes for the second table using shared maxima and compiled Boolean evaluation. It does not assert the minima as equalities. |
| `t:main, c:integer` | A | β ≥ b ≥ 1/50 implies ρ > 50b·4859/20000 for three-colourable triangle-free support. The strict half bound applies at most 4859n²/40000 edges. | `L128.Colours.weighted`, `L128.Colours.intensities`, `L128.Colours.physical`, `L128.Colours.simple`, `L128.Colours.ordinary` | Full finite implication with real weights and intensities. The discrete conclusion has n>0 and floor rounding. The axiom report records compiled checks of the products, orbits and strict signs. |

## Strong path densities and quadrilaterals

| Source label | Class | Claim | Lean declarations | Scope |
|---|---|---|---|---|
| `t:path, e:global` | A/B | Strict strong path ratio below 0.15811580413566 with two degree penalties. | `L128.Paths.Plan.finite_path` | Formal for every finite weighted kernel with real intensities, pointwise triangle condition and independent sampling with replacement. The measurable proof is written. |
| `t:main, e:path, e:four` | A/B | Density-dependent path bound and quadrilateral curve for 11/50 ≤ r ≤ 2/5, and sharp equality cases. | `L128.Paths.Plan.finite_band` | Both equivalences are formal for finite kernels, up to null sites. Bessel with the centred degree replaces the operator calculation. The reduction for measurable kernels is written. |
| `l:collision, e:correction` | A | Weighted collision inequality and its application to correct the triple calculation. | `L128.Paths.collision`, `L128.Paths.correction` | Finite weighted kernels. Zero masses and real intensities are allowed. The integral extension is in the text. |
| `l:identity, l:low, c:codegree` | B | Weighted polynomial identity, small-density inequality and regular codegree dispersion. | Written proof | Exact monomial reduction and positivity checks in the attached reader, with an independent alternate reconstruction. |
| `e:parameter` | A | Upper and lower rational bounds for the scalar envelope, with a specific lower witness. | `L128.Paths.curve_lt`, `L128.Paths.witness` | The strict upper bound holds for every positive parameter. The witness concerns the envelope alone. |
| `e:cubic, e:spectral` | A | Cubic inequality for the variable penalty and scalar implication from the spectral and path bounds. | `L128.Paths.spectral_polynomial`, `L128.Paths.spectral_step` | The inequalities for operators are premises of the scalar implication. No spectral theorem is inferred from this step. |

## Printed axioms

The following lines are verbatim from recorded Lean output. Every entry uses the clean build, including the ten-vertex computation. The JSON file records the statement and source and object hashes for each entry.

~~~text
'L128.primary_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.high_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.low_height_halves' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.paid_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos128.independent_completion' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.MaxCut.cancel_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.R609.point' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.R609.XX' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.MaxCut.internal_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.MaxCut.profile' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.MaxCut.primary_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Primary.Profile.first' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Primary.Profile.second' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Primary.Profile.general' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Primary.Profile.upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.MaxCut.atom550' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.MaxCut.gap550' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.MaxCut.strict_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Cycles.spectral_total' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.sparse_halves' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos128.deleted_cut_completion' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.PetersenCurve.finite_profile' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.PetersenCurve.Examples.rational' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.PetersenCurve.finite_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.PetersenCurve.balanced_values' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.PetersenCurve.identification' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.PetersenCurve.finite_petersen' depends on axioms: [propext, Classical.choice, Quot.sound]
'SparseHalfSuite.FiniteCheck.Petersen.exact_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.PetersenCurve.upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.PetersenCurve.extension_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.PetersenCurve.rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.PetersenCurve.tight' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.PetersenCurve.Tight.dot_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.PetersenCurve.finite_extension' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.PetersenCurve.tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.PetersenStability.finite_lambda' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.PetersenStability.finite_window' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.PetersenStability.finite_equality' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Colours.independent_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Colours.spread' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Colours.quantile' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Colours.profile' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Colours.paid_expense' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Colours.collect_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Colours.testView_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Colours.impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Colours.criterion' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Colours.Data.admissible' depends on axioms: [propext, Lean.ofReduceBool, Quot.sound]
'L128.Colours.Data.terminal' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'L128.Colours.weighted' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'L128.Colours.intensities' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'L128.Colours.physical' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'L128.Colours.simple' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'L128.Colours.ordinary' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'L128.Paths.Plan.finite_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Paths.Plan.finite_band' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Paths.collision' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Paths.correction' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Paths.curve_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Paths.witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Paths.spectral_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Paths.spectral_step' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~
