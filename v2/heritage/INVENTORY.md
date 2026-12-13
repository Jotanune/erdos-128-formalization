# Mathematical inventory at 12 December 2026

**Maintenance clarification.** The classifications below describe the evidence rechecked for this register. For the actual archived Lean results on Cayley graphs and graphon equality see the [statement-level review](../../HISTORICAL_REVIEW.md). A local check alone cannot determine whether a separate complete formal proof exists.

Cutoff 12 December 2026. Finite graphs are simple and triangle-free with nonnegative probability weights unless a different model is specified. E counts each edge once, ρ=2E(w), β is the least energy at mass 1/2. For kernels use the infimum. The unbalanced internal cut cost is i. The height is h=6(yC−∫_X a²−∫_Y ab), where a=d_Y, b=d_X, C is the crossing mass, y is the larger shore mass, x=1−y and K=390625/4272489. Letters inside an individual statement are local. File timestamps establish neither first derivation nor publication. A null obtained_on field records the absence of an independently documented date. A missing prior record means none assigned in this review. A historical bound is classified by its own proof. In particular the current strict result implies every weaker bound in the register without relying on the earlier arguments.

## How to read the register

**A** A typed Lean assertion with the specified hypotheses and archived foundational-axiom evidence. Distinguish a clean rebuild from a pre-existing audit.

**B** A written proof, possibly using published results or rational computation. Formal coverage may be partial.

**C** A scoped implication with additional inputs, a conditional calculation or a finite certificate whose use needs the stated hypotheses.

**D** Candidate, unchecked link or historical method awaiting sufficient independent audit. Its statement is a claim for review.

**E** A refuted strengthening, a discarded approach or an exploratory test. This status does not refute the original problem.

The [first record](https://doi.org/10.5281/zenodo.24823078) and [second record](https://doi.org/10.5281/zenodo.24833292) were created on 4 December 2026. Their metadata are public and the deposited files were restricted at the time of this check. The [GitHub reference revision](https://github.com/Jotanune/erdos-128-formalization/tree/c8c8bae64600a4570eacdd2c6cd82734b8b7e3d6) supplies the prior public manuscripts. A private timestamp is never used as evidence of public precedence.

The selected source audit hashed 35,458 files. Of the 6,681 documents, 212 matched a digest in the two previous publication manifests. Changed text and unpublished mathematics are different questions. A separate older archive contained 3,319 catalogue occurrences from 2,046 distinct cards. Its 909 distinct source digests were checked. Of these cards, 197 had at least one matched bilingual passage and 27 had a raw source match in the manifest. The remaining 1,849 cards without such passages include overlap, supporting calculations and abandoned approaches. They are not 1,849 omitted theorems.

This register consolidates selected statements. The JSON file supplies the evidence digests, timestamps, exact scope and formal status. The raw archival index remains separate to protect material outside the release. All reviews are internal.

## Public baseline

### archive49 · C

β < 49/2000 − 2^(−7000000) for real probability weights.

Three unweighted max-cut inputs of Balogh, Clemen and Lidický as stated in the formal interface, weighted reduction and a 99,075-leaf certificate. Archived statement distinguished from the sharper numerical leaf margins. SparseHalfSuite.Cuts.Archive.Historical.Entire.universal is conditional. The archive uses compiled Boolean evaluation in finite checks.

### archive477 · B

β < 477/20000 for real probability weights.

Published written argument, stated combinatorial inputs and rational data for 33 programs. Prior computer-assisted claim. The old formal ledger leaves a gap between physical samples and priced rows. The 13,039 row occurrences split into 10,044 square occurrences and 2,995 other occurrences. The archival status covers no complete program from initial graph to contradiction.

### cayley · B

For a nonempty central Cayley graph on a group of exponent dividing four, β=(d+λ)/(8n) for uniform weights, with λ the least adjacency eigenvalue.

Monomial representation theory and an equitable sign vector. The triangle-free bound 15/752 separately uses the unweighted signless bound of Balogh, Clemen, Lidický, Norin and Volec. Rechecked signs and finite examples. See PRIOR_ARTICLES for distinct spectral and combinatorial hypotheses. Written proof or local checks. The universal implication is not established by those checks in Lean.

### rigidity · B

At independent mass 2/5, triangle-free kernels with β≥1/50 are exactly the balanced pentagon and Petersen models up to twins.

Complementary neighbourhood classes, the sharp scalar estimate and the Walsh identity. Separate stability windows use external graphon and local results. Rechecked the finite transform, equality examples and restrictions in the older statement. Written proof or local checks. The universal implication is not established by those checks in Lean.

### inertia · C

For a simple finite triangle-free graph with at most three negative adjacency eigenvalues, all weighted halves minima obey β≤1/50.

Small-support theorem through order eleven and the Schur-complement argument in the original article. Rechecked the compatibility counts 4, 2, 2 and the distinct gluing calculations. Written proof or local checks. The universal implication is not established by those checks in Lean.

### sphere · C

If the least signless eigenvalue is at most cn on all unweighted triangle-free graphs, then q_SDP≤c/2 for all probability weights. This gives 15/188 from the published bound and 7/100 using the separate 7/50 preprint.

Unweighted signless bound. The two numerical inputs have distinct status. The implication and unconditional numerical inputs are separated here. Archived sharpSphere. The theorem is an implication with an external spectral input.

### algorithms · B

The tested spectral walk and hybrid variants admit explicit finite counterexamples above 1/50. In particular neither expected cost in the 16,384-leaf example is below 806898503/40000000000.

Original transition rules, exact perturbed instances and finite interval calculations. Method-specific barriers. They do not produce a graph with β>1/50. The archival finite verification includes Lean.ofReduceBool for large evaluations.

## Maximum cuts and support restrictions

### low1 · A

β>1/50 implies h>273/5875 for every oriented maximum cut on the positive support. In particular the entire region 0≤h≤K/2 is excluded.

Local optimality of the cut and weighted completion. No external max-cut estimate. Clean compilation. The previous numerical threshold had used a cut bound. Formal statement and literal axioms in PAPER_LEAN_MAP. Only standard foundations in the listed declarations.

### low2 · A

β>1/50 implies h>201/4000, strengthened to h>1377/25000 when ρ≥1243/5000. Both contrapositive upper endpoints are included.

The same oriented maximum cut. Positive normalized weights, with zero weights deleted separately. Clean compilation and independent arithmetic. The rest of K/2<h≤K is separate. Formal statement and literal axioms in PAPER_LEAN_MAP. Only standard foundations in the listed declarations.

### low2rest · D

The older certificate argument for the whole region K/2<h≤K uses a larger collection of interval checks.

The original hypotheses of each band and the documented height ledger. Prior written coverage is distinguished from the new direct formal result. The translation of all remaining bands has not been independently completed. Written proof or local checks. The universal implication is not established by those checks in Lean.

### low3 · C

On K<h≤3K/2 with i≤1/25 and maximum degree at most 2/5, under the stated global minimum-support selection, the older table excludes x∈[847/2500,7/20] for ρ∈[3197/10000,39999/100000].

The full prior selection rule and the relevant coloured certificates. Recorded scoped exclusions only. The D1 dashboard and later partial improvements have different domains. Written proof or local checks. The universal implication is not established by those checks in Lean.

### low4 · C

Under the original marked maximum-cut hypotheses, 3K/2<h<2K together with either ρ≥71/200 or y≥69/100 implies β≤1/50 according to the archived receipts.

Distinct coupled order-five and order-six certificates, including the additional degree cap for the imbalance branch. Scope transcription from the earlier permitted archive. A new complete rational replay was outside this review. Written proof or local checks. The universal implication is not established by those checks in Lean.

### subweight · A

If β>1/50, every subweight H of mass 1/2+t, 0≤t≤1/2, has E(H)>1/50+2t/25+t²/8. Thus ρ>73/400.

Weighted peeling proof based on the open-math-agents source attributed in the original dossier. Matched the Lean statement and pinned historical source manifest. L128.OMA.Potential.subweight_floor and density_floor. Archived typed build, with standard foundations only.

## Bipartisation profile, rigidity and kernel statistics

### profile-finite · A

The finite weighted supremum of β subject to i≤I is (√(1+32I)−1)/8−I for 0≤I≤3/100. Put t=1/2−r. For (√17−1)/8≤r<2/5 the condition i≤(1−r)t/2 implies β<rt/2.

Trace tangent, forced values on an extremal cut, signed correlations, rational constructions and approximation from within the budget. Independent discrete optimization of four nontrivial examples and a single edge. The formal theorem handles arbitrary real probability weights. L128.PetersenCurve.finite_profile and finite_extension. Standard foundations only.

### profile-endpoint · A

On every finite simple triangle-free graph with a real probability weight, i≤3/100 and β≥1/50 are equivalent to the support being a blow-up of the Petersen graph with each of the ten classes of mass 1/10. Then i=3/100 and β=1/50.

Signed correlations, three pairs of orthogonal columns, orientation, parity, a ten-site quotient and the pushforward of halves. Independent audit of both implications, all incidences and the moment reduction on eight binary words. L128.PetersenCurve.finite_petersen, identification and balanced_values. Standard foundations only.

### profile · B

For triangle-free kernels and separately for finite probability weights, sup{β : i≤I}=(√(1+32I)−1)/8−I when 0≤I≤3/100. At 3/100 only balanced Petersen attains equality.

Weighted independent completion, common tangent for two cut estimates, examples and equality analysis. Reviewed derivation, normalizations and finite examples for the bilingual article. Written proof or local checks. The universal implication is not established by those checks in Lean.

### profile-window · A

Fix η=2·10⁻¹⁴. On finite simple triangle-free graphs with nonnegative probability weights, i≤3/100+η implies β≤1/50−min(η,d₁/6000), with β=1/50 precisely on the balanced Petersen model on the positive support. For 0≤λ≤1/4, β−λi≤1/50−3λ/100−d₁/6000 if (i≤3/100+η and β≥1/50−η) or just d₁≤10⁻⁸.

Reconstruction from a minimum cut or a real coupling, sixty trial halves, perturbation of their law and recovery of a balanced coupling. Ordered edit distance includes fractional assignments. Rechecked 158 local modules and independently recovered the 300 activation inequalities and the two exact remainder gaps. L128.PetersenStability.finite_lambda, finite_window, finite_equality. Standard foundations only.

### linear · B

For general triangle-free kernels, set η=2·10⁻¹⁴. If i≤3/100+η, then β≤1/50−min(η,d₁/6000). For 0≤λ≤1/4 one has β−λi≤1/50−3λ/100−d₁/6000 if additionally β≥1/50−η or whenever d₁≤10⁻⁸ alone.

Here d₁ is ordered edit distance to balanced Petersen over all couplings. The simultaneous local estimates use the ten-type tolerances in the proof. Checked exact calculations on 1,024 binary assignments, sixty trial halves and boundary arithmetic. The graphon extraction argument is written. The finite simple case is recorded separately. Written proof or local checks. The universal implication is not established by those checks in Lean.

### whole-curve · D

Proposed relation i−β≥4(i+β)² for every triangle-free kernel and for every prescribed internal cut cost i≤21/128. Proposed strictness for i>3/100.

Additional argument above the profile, using the older universal 93/4000 estimate past 5/128. This extension is distinct from the audited profile. Global compatibility of the regimes and the kernel limit require independent review. No full Lean derivation identified here.

### regular · D

For regular triangle-free kernels of degree 0<r≤2/5 write e=1/r−2, M=t(C₄)/r³, s=(1−M)/e. Proposed 0≤s≤1/2 and 1−es/(1−s)≥(1−3s+4s²−(1−2s)√((1−s)²+4s²))/(2(1−s)).

Averaged codegrees and a cubic positivity relation. Requires an independent sign check on the whole parameter range and of the regular kernel passage. No full Lean derivation identified here.

### finite-paths · A

For a finite real symmetric kernel W in [0,1] with WᵢⱼWᵢₖWⱼₖ=0 pointwise and nonnegative probability weights, the penalized strong path and cycle inequalities in the next two entries hold, including both equality criteria.

Sample with replacement. The finite proof uses the coincidence correction, an exact moment decomposition, Bessel with the centred degree and the classification on the positive support. Independent moment tests and exact polynomial signs. The classification is by strongly regular parameters, without a uniqueness assumption. L128.Paths.Plan.finite_path and finite_band. Standard foundations only.

### paths · B

For a symmetric triangle-free kernel W with values in [0,1] and d=W1, D=Wd, r=∫d, x=∫d²>0, y=∫d³, z=∫dD, u=t(C₄), one has z−u+2(x−r²)/25+(y−z)/100<0.15811580413566x.

Irregular path and four-cycle estimates, with strong homomorphisms and repeated sites allowed. Independent recovery of 28 moments by thirteen separating finite weighted examples. Exact strict comparison by polynomial interpolation. This improves the cited 15/94 bound on the strong path expression. No claim of an improved signless Laplacian constant. L128.Paths.Plan.finite_path for finite kernels. The measurable extension is written.

### quadrilaterals · B

With the preceding notation, 11/50≤r≤2/5, A=t²+3t+1 and r=A/(t(t+3)²), put F=(1−2r)(t+1)/A. Let K=3(r−21/100)/2, replacing it by max(K,2/25) for r≥1/4. Then z−u+K(x−r²)+(y−z)/100≤Fx and u≥(r−F)x+4K(x−r²)/5≥(r−F)r². Equality in the path estimate or the absolute cycle estimate occurs precisely on uniform blow-ups of strongly regular graphs with parameters (100,22,0,6), (16,5,0,2) or (5,2,0,1).

The positive root t is unique. The proof uses the compact self-adjoint spectral theorem, collision correction, the moment decomposition and the zero-defect twin classification. Independent scalar and coefficient checks. Regularity at equality is derived. The Clebsch value is already sharp in the cited theorem of Razborov. L128.Paths.Plan.finite_band for finite kernels. For arbitrary graphons the operator and equality arguments are written.

### trim · D

For an oriented edge in a binary triangle-free kernel, take U to be the union of the two neighbourhoods, C=E(U), δ=mass(U)−1/2≥0, p=d_U. Proposed for 0≤G<D is β≤C−Dδ+δ²/4+(Dδ+G/2−2C)₊+∫_U(D−p)₊(p−G)₊/(D−G).

Arbitrary prices and common-neighbour identities. Typical oriented edges in the measurable case. The different domains for binary and [0,1] kernels must be retained. No full Lean derivation identified here.

### variable-degree · D

Using the path notation and 0.2617≤r≤0.315, let D=t²+3t+1, r=D/(t(t+3)²), 0.98≤t≤1.427, F=(1−2r)(t+1)/D. Proposed Fx−z+u−(x−r²)/100>r³(r−0.24)/100+r(β−0.023)/A₁(t).

A₁ is the explicit function from §5 of the manuscript. The scalar D is local to this formula. Pending review of the elimination, signs and cost of repairing nonconstant degrees. No full Lean derivation identified here.

### balance-barrier · E

The unrestricted inequality 2γ−i≤1/20 is rejected by the recorded family tending to Petersen. Its value is 1/20+t²(1−300t−1620t²) for 0<t≤3/1000, with γ the minimum total cost among balanced cuts.

The explicit weighted construction and its finite minimizations. The negative status applies to the proposed unrestricted strategy. The counterfamily does not disprove the sparse half conjecture. No full Lean derivation identified here.

### balance-local · D

The guarded local assertion is that for some ε>0, d₁<ε and i≥3/100 imply 2γ−i≤1/20−d₁²/1000.

Ordered distance as in the linear stability result. Qualitative sequential argument. A radius has not been certified. No full Lean derivation identified here.

### clebsch · C

For weights on Clebsch assume w_i+w_j≤9/40 for every distinct nonadjacent pair. Conditional on the specified cell cover, β≤1/50−d²/80000 with d² the least squared Euclidean distance to one of the sixteen uniform Petersen vectors.

Clebsch in the parity-sign model. Depends on the geometric cover and the interpretation of all candidate halves. Replayed the arithmetic reader, including 32×136=4352 evaluations. The independent physical audit of the full cover is pending. No broader graph theorem is inferred. No full Lean derivation identified here.

## Coloured samples, low density and weighted models

### Vega · C

For a graph admitting a homomorphism to the thirteen-site Vega graph Υ₂⁰⁰ the proposed consequence is β≤1/50 for all weights. The equality model on the support is a balanced complete blow-up of C₅.

Face certificates credited to DonnieFi in open-math-agents, pull requests 147839 and 261787, plus the crown and equality arguments. Replayed the arithmetic reader over 714 leaves. The five external code inputs were checked for numerical content without compiling the external programs. Keep the claim conditional on their physical coverage. No full Lean derivation identified here.

### density · A

For triangle-free support and symmetric zero-diagonal intensities in [0,1], β≥b≥1/50 implies ρ>(7751/800)b. For b=1/50 the threshold is 7751/40000. With n≥1 and e(G)≤7751n²/80000 the strict floor-half conclusion holds.

Selective neighbourhood deletion, cubic continuation, the fixed-mass law, independent edge coins given sampled sites and 48 conditional Gram blocks. Independent recovery of all 2,289 policies and 5,693 price cells. The maximum of the 410 upward-rounded totals on the finer grid is −419607095666135867247439/10³⁰ at host 402. The original table had a positive sign at the empty graph. The corrected weight was checked directly. L128.Density.intensities, original, physical and ordinary. The analytic input is L128.Tariff.rates_valid. Lean.ofReduceBool is used for finite checks. No external graph assumption remains.

### adaptive-selection · B

For the two-form adaptive selection on four roots, the resulting inequality holds even if both forms vanish. At a fixed price and choice, an exchangeable eight-position law satisfies all scalar localizations and violates the adaptive inequality.

A square identity and a quadratic majorant. In the example at R=969/5000 the fixed form has 16 positive Schur pivots and the adaptive quotient is below −26/10⁶. Recomputed the example by reverse Schur elimination and direct differentiation. No graph-realizability claim or separation against all prices. L128.Density.adaptive proves the conditional row inequality. The separate exchangeable example is checked by exact rational arithmetic outside its scope.

### union · D

Writing U for the maximum mass of a union of two nonadjacent neighbourhoods on the positive support, including equal roots, the proposed criterion is U≤1/2 and 0.31131≤ρ≤0.332 imply β<1/50.

The stated two-root certificates and their support guards. Further audit needed before publication. No full Lean derivation identified here.

### three-colours · A

For three-colourable triangle-free support, real probability weights and symmetric zero-diagonal intensities in [0,1], β≥b≥1/50 implies ρ>50b·4859/20000.

One common quantile selector, six-site and five-site tests, exact integer Gram expansions and permutation averaging. Independent exact enumeration of 622,995 labelled cases, 307 orbit representatives, and both terminal tables. Earlier work of faddat announced a non-strict 243/2000 edge bound. Its weighted non-strict extension follows by approximation. L128.Colours.intensities, simple and ordinary connect the second witness to the physical graph, with compiled evaluation for 66 matrix products, orbit reductions and 307 terminal signs. The first table is a separate arithmetic check.

## Universal estimates and rational witnesses

### S130 · C

Earlier strict estimate β<117/5000 on finite graphs with probability weights.

As a consequence of the audited 23/1000 argument. The specific older certificates have their own acceptance conditions. Recorded as a weaker implication. This review did not rerun every superseded certificate. Written proof or local checks. The universal implication is not established by those checks in Lean.

### S136 · C

Earlier strict estimate β<233/10000 on finite graphs with probability weights.

As a consequence of the audited 23/1000 argument. The specific older certificates have their own acceptance conditions. Recorded as a weaker implication. This review did not rerun every superseded certificate. Written proof or local checks. The universal implication is not established by those checks in Lean.

### S138 · C

Earlier strict estimate β<93/4000 on finite graphs with probability weights.

As a consequence of the audited 23/1000 argument. The specific older certificates have their own acceptance conditions. Recorded as a weaker implication. This review did not rerun every superseded certificate. Written proof or local checks. The universal implication is not established by those checks in Lean.

### S150 · C

Earlier strict estimate β<1453/62500 on finite graphs with probability weights.

As a consequence of the audited 23/1000 argument. The specific older certificates have their own acceptance conditions. Recorded as a weaker implication. This review did not rerun every superseded certificate. Written proof or local checks. The universal implication is not established by those checks in Lean.

### S159 · C

Earlier strict estimate β<11617/500000 on finite graphs with probability weights.

As a consequence of the audited 23/1000 argument. The specific older certificates have their own acceptance conditions. Recorded as a weaker implication. This review did not rerun every superseded certificate. Written proof or local checks. The universal implication is not established by those checks in Lean.

### S170 · C

Earlier strict estimate β<29/1250 on finite graphs with probability weights.

As a consequence of the audited 23/1000 argument. The specific older certificates have their own acceptance conditions. Recorded as a weaker implication. This review did not rerun every superseded certificate. Written proof or local checks. The universal implication is not established by those checks in Lean.

### S194 · C

Earlier strict estimate β<463/20000 on finite graphs with probability weights.

As a consequence of the audited 23/1000 argument. The specific older certificates have their own acceptance conditions. Recorded as a weaker implication. This review did not rerun every superseded certificate. Written proof or local checks. The universal implication is not established by those checks in Lean.

### S198 · C

Earlier strict estimate β<231/10000 on finite graphs with probability weights.

As a consequence of the audited 23/1000 argument. The specific older certificates have their own acceptance conditions. Recorded as a weaker implication. This review did not rerun every superseded certificate. Written proof or local checks. The universal implication is not established by those checks in Lean.

### S207 · C

Earlier strict estimate β<461/20000 on finite graphs with probability weights.

As a consequence of the audited 23/1000 argument. The specific older certificates have their own acceptance conditions. Recorded as a weaker implication. This review did not rerun every superseded certificate. Written proof or local checks. The universal implication is not established by those checks in Lean.

### S209 · C

Earlier strict estimate β<921/40000 on finite graphs with probability weights.

As a consequence of the audited 23/1000 argument. The specific older certificates have their own acceptance conditions. Recorded as a weaker implication. This review did not rerun every superseded certificate. Written proof or local checks. The universal implication is not established by those checks in Lean.

### S210 · A

β<23/1000 for every finite simple triangle-free graph with a real nonnegative probability weight. For n≥1, there is a set of ⌊n/2⌋ vertices spanning fewer than 23n²/1000 edges. For n=0 the non-strict version holds.

The six rational programs, joint sampled laws on up to ten positions, physical prices and integer rounding. Both partition estimates are now proved in Lean. There is no external mathematical premise at the terminal declaration. The source, input, object and dependency digests of 2,877 local modules agree with the archived compilation receipts. A clean rebuild and the overall release audit are separate checks. L128.Bound23.original, beta_lt, finite_strict and finite_weak. All four report propext, Classical.choice, Lean.ofReduceBool and Quot.sound. See THRESHOLD_FORMAL for the literal output and scope.

### S211 · C

At ρ=2783/10000, b=23/1000 the reduced order-eight cone has a relatively open 371-dimensional subset violating the coexistence price.

3,079 archived prices plus 125 additional directions. The coexistence constraint is omitted. Finite cone statement under the archived rational certificate. No graph follows. No full Lean derivation identified here.

### S212 · C

Throughout that cone, if u is the probability of even parity of the four-site edge count and v is the simultaneous probability on two disjoint four-site groups, v−u²>3/2000000.

3,204 directions, 48 Gram conditions, 38 equalities and the separation certificate. A genuine iid graph law has v=u². The exclusion at this density depends on the physical price derivation. No full Lean derivation identified here.

### S213 · C

β≥229/10000 requires ρ≤98859992593329015439525784992819/300500109161767476885145582480000.

Dense regime from 3197/10000 to 1/2, plus weighted Mantel. Original rational receipt recorded with endpoints retained. No full Lean derivation identified here.

### S214 · C

At ρ=343/1250, b=229/10000 a positive rational law on 410 eight-site types passes the 48 Gram tests, all disjoint two-group independence identities, 77 guards and 3,124 prices. The section with fixed four-site marginal has relative dimension 351.

The original finite certificate and specified directions. A barrier for this relaxation only. This law cannot by itself furnish a counterexample. No full Lean derivation identified here.

### S215 · C

β≥229/10000 requires ρ≥124539533437813000704145667167/500000000000000000000000000000. The separate assumption β≥9/400 requires ρ≥0.230601692728758571637477037900.

Lower-bound certificates from the inverse reconstruction and their price hypotheses. Original rational receipt, endpoints retained. No full Lean derivation identified here.

### S216 · C

The specified eight-site witness extends to a positive nine-site law preserving disjoint independence. No extension preserving even just the 2+7 independence requirements passes all odd Gram tests.

The same eight-site law must be fixed in the two assertions. Independent extension and odd positivity are distinct requirements. No full Lean derivation identified here.

### S217 · C

β<229/10000 at the exact four-site law 10⁹p₄=(181446347,266235504,271588128,83252540,33610422,135458460,28408599).

Order is empty, one edge, wedge, star, matching, path, cycle, with isolated sites added. A single compatible nine-site extension is used. Fixed marginal only. No full Lean derivation identified here.

### S218 · C

β<229/10000 at the stated three-coordinate centre.

Coordinates are ρ, v=3∫d² and z the mean score (0,0,9,6,0,21,40) on the seven types in the order above. Centre (343/1250,113237133/500000000,1731195003/250000000). No fixed four-site distribution is required. No full Lean derivation identified here.

### S219 · C

β<229/10000 when the offsets r,d,e satisfy |r|≤10⁻⁷, |d|≤10⁻⁶ and |e|≤1/40000 simultaneously.

Coordinates are ρ, v=3∫d² and z the mean score (0,0,9,6,0,21,40) on the seven types in the order above. Centre (343/1250,113237133/500000000,1731195003/250000000). The two polynomial support inequalities are derived on [249/1000,59/200]. The small box does not cover that density interval. No full Lean derivation identified here.

### S220 · C

β≥229/10000 requires 124539533437813000704145667167/500000000000000000000000000000≤ρ≤10660985829090144933464498476817/34000000000041905237495175809000.

The prior interval, 57 prices, 96 Gram rows, 154 guard endpoints and 38 affine links. Independent reconstruction of all 820 rational charges from the archived columns. Validity of the underlying physical rows is a separate premise. No full Lean derivation identified here.

### S221 · C

β<229/10000 in each closed box |r|≤R, |d−33r/20|≤W, −C≤e−983r/20+47d/20≤D. In units 10⁻⁶ the tuples (R,W,C,D) are (300,120,750,750), (250,120,800,1750), (100,160,760,1000).

Coordinates are ρ, v=3∫d² and z the mean score (0,0,9,6,0,21,40) on the seven types in the order above. Centre (343/1250,113237133/500000000,1731195003/250000000). Centered offsets are r,d,e. These are exclusions in three moments, with overlap permitted. They do not prove a universal bound. No full Lean derivation identified here.

### S222A · C

For 2,842 policy rows the adjusted charge U−ΔF has nonnegative pairing with ((1−t)²π,2t(1−t)π,t²π), t=(ρ−K)/(H−K) on the stated interval.

The lower density bank and the pricing normalization of the receipt. Here K=249/1000, H=59/200, β≥229/10000+Δ, 0≤Δ≤1/10000. These symbols are unrelated to cut height. Individual policies only. No full Lean derivation identified here.

### S222TV · C

The corrected rational nine-site law at ρ=343/1250 and b=459/20000 has 125 odd Gram blocks of total rank 8,074 in dimension 8,112. Its 2+7 identities pass and its 3+6 and 4+5 identities fail.

The 107 split identities tested, the 77 guards and 3,124 prices on its marginal. A separation example only. Failure of full disjoint independence excludes the claimed law as an iid graph law. No full Lean derivation identified here.

### S223 · C

The candidate joined interval under β≥229/10000 is 124539533437813000704145667167/500000000000000000000000000000≤ρ≤23791116799517958926966877488671/77333333333326400095988139825000.

The previous interval and all 40 prices. Geometric blocks, quota tests and the joint price need simultaneous physical justification. Independent recomputation of 820 charges and the joined cap. No completed consolidated manuscript or separate final geometric audit was found. Report only the conditional arithmetic. No full Lean derivation identified here.

## Methods, obstructions and latest team receipts

### uniform-law · A

On every finite simple triangle-free graph, let H≥0 be a real vertex weight of total mass M>0. For every 0≤a≤M there is a finite probability law on real subweights 0≤F≤H such that every outcome has mass a, the mean at v equals a Hᵥ/M at every vertex, and the expected unordered energy is at most 8a³/(27M). For the single edge of weights 1/2,1/2 and a=3/4 the constant 8/27 is best possible.

Uses the two balanced partition estimates of Balogh, Clemen and Lidický, 10 Problems for Partitions of Triangle-free Graphs, DOI 10.1016/j.ejc.2023.103841. Both inputs are now discharged in Lean for this argument. Separate geometric and integer audits. The cost bound is in expectation. The extremal edge was noted in the qper74 discussion. L128.Balance.selection and L128.Selection.sharpness. The former uses Lean.ofReduceBool for finite checks, the latter standard foundations only.

### acceleration · D

For 67/250≤ρ≤59/200 the earlier direct estimate was β<230949/10⁷.

Uniform continuation of an archived square certificate. Superseded by the stricter universal target. No separate acceptance of the original price table. No full Lean derivation identified here.

### cyclic-finite · A

On every finite probability distribution, let X,Y,Z be independent draws. For a real function f invariant under cyclic rotation and a real function h with E[h(x,Y)]=0 at every x, E[f(X,Y,Z)²]+3E[h(X,Y)²]−6E[f(X,Y,Z)h(X,Y)] equals the expected square of f(X,Y,Z)−h(X,Y)−h(Y,Z)−h(Z,X), and is nonnegative.

Only row centring of h. The same issue arises even if its transpose is not centred. The product h(X,Y)h(Y,Z) vanishes in expectation by first averaging over Z. Cyclic rotation accounts for all mixed products. L128.Helpers.square and centered. The separate helper record gives the exact signatures and reports. Only standard Lean foundations.

### eight-finite · A

For eight independent draws x,y,z,u,v,r,s,t from any finite probability law, write F₁=F(x,y,z,u,v), F₂=F(x,y,z,r,s), H₁=H(x,y,z,u,v), H₂=H(x,y,r,s,t). Then E[F₁F₂+3H₁H₂−6F₁H₂]≥0 under the two pointwise identities below.

F is invariant under the cyclic rotation of its first three entries. H(x,a,b,c,d)+H(x,b,a,c,d)+H(x,c,a,b,d)+H(x,d,a,b,c)=0, including coincidences. The same distribution applies to all eight positions. The first term ignores the eighth position. Conditional averaging over the other slots gives the preceding square. L128.Helpers.center_from_four, tr_product, eight_square and eight. The separate helper record gives the exact signatures and reports. Only standard Lean foundations.

### cyclic · B

For iid X,Y,Z and symmetric f with E[h(x,Y)]=0 for every x, E[f(X,Y,Z)²]+3E[h(X,Y)²]−6E[f(X,Y,Z)h(X,Y)]≥0 for real square-integrable functions.

Cyclic rather than arbitrary orientation. Five-position statistics satisfying the local centring identity reduce the row to eight positions. Expand the expected square of f(X,Y,Z)−h(X,Y)−h(Y,Z)−h(Z,X). The three cross products between the h terms vanish by conditioning on the first two arguments in cyclic order. Symmetry gives equal mixed terms. Written identity.

### eight-law · B

There is a rational exchangeable law with full triangle-free support on eight vertices, edge probability 343/1250 and three-vertex path probability 113237133/500000000, dissociated and passing all common-root tests with k+2m≤8 before expansion, yet without an infinite exchangeable extension. At the same edge density separation persists on a relatively open set of dimension 355. Fixing the whole four-vertex marginal leaves an affine section of dimension 351.

Incoming witness, exact 48-block test, cyclic inequality for extendible laws and local coordinate argument in the article. Two internal reviews of the witness and article have matching article, data and checker digests. The common-root order is counted before cancellation. Only the independent finite-draw identity is formal in the helper record. The determinant and separating sign checks are external exact computations.

### cyclic-witness · C

The order-eight witness at 343/1250 violates the particular cyclic row, whereas the 2783/10000 witness passes it.

Coefficient identification and the archived normalized cyclic test. A specific separation rather than a new β bound. No full Lean derivation identified here.

### marked-roots · D

The two rational laws can reportedly be realized in mixtures of finite weighted graphs after conditioning six draws to visit six marked sites of mass 1/55 exactly once, an event of probability 720/55⁶.

Conditioning on the marked event, distinct component laws, identical event probability. This realization would not supply either unconditioned iid law. The constructive mixture still requires independent audit. No full Lean derivation identified here.

### complementary · A

For a finite simple graph, let w=X+Y be a real probability weight with X,Y nonnegative, d=2 mass(X)−1≥0, x=2E(X), y=2E(Y). If every physical half costs at least b and F is a finite random subweight of X of mass d/2 with mean dX/(1+d), write K=(1+d) times the mean of 2E(F). Then 2b(1+d)≤(1−d)x+K and 2b(1+d)≤y+d(ρ−x)+K.

No triangle restriction or disjointness of supports is needed. The law of F is a nonnegative probability weight. Expand the energies of the two physical halves X−F and Y+F and use the prescribed mean in each cross term. L128.Helpers.complementary. The separate helper record gives the exact signatures and reports. Only standard Lean foundations.

### two-halves · A

For a finite simple graph suppose β≥b>0, X+Y=w with nonnegative X,Y, d=2 mass(X)−1≥0, x=2E(X), y=2E(Y), and X=A₀+A₁ is a sum of two independent subweights. Then d<1, x≥2b(1+d)/(1−d) and 4bd²/(1−d)≤d(x−2b)≤y−2b+(ρ−4b)d.

Independence is a property of the support of each subweight separately. No triangle restriction is imposed. Each mass aⱼ is below 1/2, hence aⱼ>d/2. Choose j with probability 2aⱼ/(1+d) and set F=dAⱼ/(2aⱼ). Then E(F)=0 and its mean is dX/(1+d). This recovers the preceding inequalities with K=0. L128.Helpers.two_halves. The separate helper record gives the exact signatures and reports. Only standard Lean foundations.

### fusion · D

The proposed common quadratic form combines four root sizes at order nine on 59/200≤ρ≤7839/25000 under β≥229/10000 for the half prices.

Nine iid positions with replacement. Pure Gram and density identities require no half assumption. A formula alone does not establish a further interval exclusion. No full Lean derivation identified here.

## One-third threshold

### third · B

If d≥1/3 almost everywhere on a triangle-free kernel, β≤1/50 with equality only at the complete balanced C₅ model up to null sets. The same holds for finite weights on their positive support.

See the manuscript for the classification theorem used on the strict side, the external independence bound, and the previous rigidity theorem. Separate second reading and finite reconstruction. The comparison with Bispo, Mendonça and Mota is with Theorem 1.1 of arXiv:2612.17292v1 under strict minimum degree greater than n/3. See the separate review of the actual formal implications. The full graphon theorem is a written statement.

### third-finite-reduction · A

A maximal finite triangle-free graph with a strictly positive probability weight, minimum weighted degree at least 1/3 and β≥1/50 satisfies the four-occurrence property or admits three colours. The former property requires that every list of 3m vertices has a vertex adjacent to more than m positions, counted with repetition, for m=1,2,3,4.

The four-occurrence split, exact twelve-site catalogue, loss analysis, cyclic count and positive-weight transfer. Rechecked the finite cyclic count with coincident images and both branches of the ordered-array inequalities. SparseHalfSuite.Graphon.Third.finite_reduction, with weighted_vega and small_hexagon. The prior even-order input is now proved. Standard foundations only.

### third-finite-strict · C

In finite triangle-free graphs with nonnegative probability weights and degrees strictly above 1/3 at every site of positive mass, β≤1/50, under the stated unweighted classification of maximal graphs satisfying the four-occurrence property.

The explicit Finite.StrongBT hypothesis identifies the graph as a blow-up of an Andrásfai or Vega template with specified optional deletions. The reduction restricts to the positive support before maximal extension. SparseHalfSuite.Graphon.Third.Finite.strict_degree. The classification is a typed mathematical premise.

### third-window · B

There exists η>0 such that ∫(1/3−d)₊≤η implies β≤1/50 on triangle-free kernels and finite real weights.

The endpoint and rigidity, graphon compactness, finite model enumeration and the cited pentagon neighbourhood theorem. No explicit positive radius is asserted. The independent enumeration checks 41 and 73 tetrahedral leaves and their 1,140 polarizations. Written proof or local checks. The universal implication is not established by those checks in Lean.
