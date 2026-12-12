# Finite stability at the Petersen endpoint

This internal review extends the profile assessment in
PETERSEN_FORMAL_REVIEW.md. It covers the two inequalities and the
classification in Theorem 1.3, source label `t:window`. The manuscript
also treats fractional edge intensities and arbitrary graphons by
written arguments. The Lean results reviewed here concern finite
simple triangle-free graphs with real, nonnegative vertex weights of
total mass one.

## Range of the three conclusions

Put η = 2/100000000000000. The minimum internal energy of a
bipartition is i and the minimum half energy is β. Both use edges
once. The distance d₁ uses the ordered product of two independent
draws from the same coupling. In particular its normalization differs
by a factor of two from that of the edge energies.

The theorem finite_lambda requires either both scalar bounds
i ≤ 3/100 + η and β ≥ 1/50 − η, or the single metric bound d₁ ≤ 10⁻⁸.
For any λ in the closed interval [0,1/4] it yields

\[
 \beta-\lambda i\le 1/50-3\lambda/100-d_1/6000.
\]

With i ≤ 3/100 + η alone, finite_window gives
β ≤ 1/50 − min(η,d₁/6000). In that same range finite_equality
characterizes β = 1/50 by a map onto the ten Petersen labels with
mass 1/10 on each. On the positive support two vertices are adjacent
exactly when their label pairs are disjoint. The condition places no
requirements on adjacencies to zero-weight vertices.

## Reconstruction and assignment

The proof of recognize starts at a minimizing cut. The cost of the
smaller side, the two tangent inequalities and the cap on total
internal cost give Bounds. Its factor and merged estimates keep their
sign at the critical side size. Column and pair correlations then give
three separated pairs of neighbourhoods. Orientation and parity on
the smaller side supply the other four classes. The proof estimates
the uncovered mass and the missing edge mass before invoking the
local argument. No proposed ten-class assignment is an input to
finite_lambda in this branch.

The proof of seed_close uses an arbitrary real coupling, including
splits of a single vertex. The set of couplings is nonempty by taking
a tenth of each vertex weight on each label. From the infimum
condition one can choose an edit cost strictly below 2·10⁻⁸.
Ordered missing mass is bounded by that cost. The unfilled mass is
zero, so the seed budget of 1/2000000 follows even at the metric
endpoint. In both branches the seed is allowed to be fractional.
Triangle-freeness makes the retained classes disjoint and suppresses
all edges between forbidden label pairs.

A minimum cut of cost at most 3/100 follows one of the stars on the
retained positive sites. For a cost at least 3/100 the λ = 0 bound
already gives the penalized estimate. Thus the finite argument for
the theorem only needs the star assertion in the former range.

## Independent finite arithmetic

I regenerated the maximal independent sets from all 1,024 subsets
of the ten labels. The minimum internal edge count has ten oriented
minimizers. Selecting five-sets with exactly two internal edges gives
the sixty halves without using the star enumeration in the formal
proof. Their threshold is the maximum internal degree, equal to the
minimum degree into the set from outside. For each of five reference
stars I reconstructed the two probability laws from the six orbit
weights in Section 7. These agree entry by entry with the integer
weights on denominator 2,400. The vertex identities hold exactly,
the least adjusted edge price is 1/12 and each type occurs three
times as the unique positive deficit in the threshold-one hands.

The independent calculation covers all 5 × 2 × 2 × 15 = 300 choices
of star, endpoint, side and maximal independent support. It forms
the affine minorant for the indicated branch and minimizes it by
checking every vertex of the corresponding cube. Each ordinary
neighbourhood inequality has zero slack at its minimum. Among the
remaining 150 lower bounds, fifty attain the guaranteed margin of
1/25 above the base price. The 9,360 selected terms count the
activations before multiplying by their weights. The exact table
is in PETERSEN_STABILITY_CHECK.json.

In the notation of Sections 6–8, R = A+s and D counts missing edges
once. The finite proof pays at most

\[
 (A^2+s^2)/2 + R(R+22D)/2 + \lambda A^2/2
 \le 9R^2/8 + 11RD.
\]

With R ≤ 203/2000000, the remaining coefficients after paying the
claimed R/6000 + D/15 have lower bounds 919/48000000 and
3301/6000000, respectively. The clipped assignment has mass
1−R/2. Completing its two marginals costs at most R in ordered
distance, whence d₁ ≤ R+2D. This suffices even with the looser
quadratic estimate. For equality the formal proof first gets zero
imbalance and zero residual, recovers i ≤ 3/100, and invokes the
already checked endpoint equivalence. No inference from uniqueness
of an optimizing coupling is needed.

## Formal audit and reproduction

The terminal dependency key is
0a26073ad861d8fd181afc635cdd1f1cbcedcdd79e4f45a28887ead3a0422b33.
I checked the 158 local compilation records against source, direct
imports and object hashes. The 87 modules in the stability extension
contain 249 reported axiom queries. All three printed statements are
in PAPER_LEAN_MAP.json and all 249 reports are in PETERSEN_STABILITY.json.
No compiled Boolean evaluation occurs in the local dependency graph.
The three terminal reports are

~~~text
'L128.PetersenStability.finite_lambda' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.PetersenStability.finite_window' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.PetersenStability.finite_equality' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

After rebuilding PetersenStability.Main with the distribution, run

~~~sh
python -I -S -B verify_bridges.py --formal FORMAL PetersenStability.Main
python -I -S -B verify_profile_stability.py
~~~

Here FORMAL designates the directory containing src, obj and receipts.
The second command is independent of the Lean build. The internal
assessment is favorable for the finite simple-graph statements under
the hypotheses above.
