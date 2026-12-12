# Physical bridge review for the strict bound at 23/1000

Internal cross-check of the complementary profiles, support and signed-density entries, the branched purchases and their order-eight projections. A mathematical argument for each mechanism and the exact reconstruction of its inputs are separate requirements. This review does not change the acceptance criterion for the final theorem.

The additional order-nine and order-ten calculations are reviewed separately.

## Complementary profiles

In `L128.Curve.profile_partitions`, the input graph is finite and triangle-free. The split consists of two nonnegative complementary subweights of masses \((1-u)/2,(1+u)/2\). Their supports may overlap. The counterexample hypothesis is a lower bound of \(b=23/1000\) on the cost of each physical half, and \(p\) denotes twice the edge cost. The quota input is supplied by the formal partition proof. No regularity of the graph or positive lower bound on its weights is assumed.

For the first deletion step, writing \(a\) for the normalized random degree and \(J\) for the sum of neighbouring degrees gives \(\mathbb E J=\mathbb E a^2\). This is an exchange of the vertex and neighbour indices, including all repeated draws. If the proposed saving is too small, the two choices of deletion according to \(a\le q\) or \(a\ge q\) make \(J-ra<(a-r)^2\) everywhere on the sampled support. At \(r=8b\) the quadratic comparison is \(1058/23683>1/25\), and its derivative is positive up to \(r=1/2\). The cut at \(u=0\) is itself a half. In the first-contact argument the comparison at \(1/5\) is already strict, and continuous reduction of a putative counterexample gives equality at a least failing mass. The square remainder in the small-neighbourhood case has constant \(799/4000000>0\). The other case uses \(4b>2/25\).

I rederived the seven improvements from the table in the paper. For each old coefficient \(j\) project \((u-\lambda-4b)/(1+2j)\) onto its old interval. The resulting minimum on the entire interval also bounds the minimum restricted to \(v\le u\). I used values at the two endpoints and the two trisection points to interpolate the Bernstein coefficients, with a fifth check at the midpoint. The degrees are at most three because both the minimizer and the multiplier are affine on each resulting interval. The numbers of tests were \(6,6,9,10,15,12,17\), totalling 75, plus seven partial removals. The only extra bisections start at \([7/10,35497/44665]\) and its right half. The respective smallest coefficients for full and partial removal are
\[
  \frac{6228164271264833}{1782099755592500000000},
  \qquad \frac{861}{7812500}.
\]
All endpoint inequalities \(0<\lambda<M/2\) are strict, so replacing the target by a smaller observed density in the deletion estimate increases its left side. For the light side, filling from the complement by the quota law and by deterministic scaling gives the two expressions used in the paper. All 26 cleared comparisons, including both branches at \(u=1/2\), are nonnegative. At \(u=1/5,\rho=3197/10000\) the deterministic lower bound \(23/50000\) rules out independent mass \(2/5\). Run `python -I -S -B verify_profile_signs.py` to reproduce `PROFILE_SIGNS.json`.

## Reserve law

The saving \(G(q,r)=v^2r^2/(4v+r)\) with \(v=q(1-q)\) is zero on either axis. In `Curve.Reserve.gain`, the output law has prescribed mass in every outcome and sitewise mean \(qU\). Its expected-energy argument is divided by two because it uses the one-counted convention. The optimization over a smaller subweight is valid even with zero capacities. One may maximize jointly in an auxiliary parameter \(z\), since the saving on a subweight of mass \(M\) and doubled energy \(p\) is the maximum of
\[
 (2zv-z^2)p-4vz^2M^2.
\]
At a positive optimum in the nontrivial case the maximizing \(z\) lies in \([0,1]\). The one-sided variation at a positive site gives \(a\ge4vr/(8v+r)>0\) for its normalized degree. A site with \(D\ge ar\) exists by exchange of the two sums and nonnegative variance. Triangle-freeness makes the neighbourhood independent and gives \(2D\le r\). Thus the induction on the positive support loses at least one site and keeps positive residual mass.

The two mixtures use probabilities \((q,1-q)\) or \((a,1-a)\), respectively. Substituting \(y=(q-af)/(1-a)\) verifies the mass and the two marginals directly. The coefficient of the variance gain is \(xt\) in the notation of the paper. In the first case \(t\ge xr\) gives both \(r'\le (1-x^2)r\) and \(t^2\ge x^2(r-t)^2\). The second case reduces to monotonicity of the nonnegative harmonic term and a polynomial comparison with \(1-z^2\). The diagonal \(a=q\) is feasible in both cases. Extension from the chosen subweight uses the exact marginal, so the cross term is the same as for proportional filling.

For the marked reserve \(m>1/5\), \(B=m+u\) and \(0\le V\le B^2/8\). Both complementary choices save \(u^2m^2V^2/[B^4(um+V)]\) in doubled cost when \(uV>0\). On the axes the unexpanded square has vanishing cross term. In the auxiliary comparison \(s=u/B\) one has \(1/(1-s)\le6\) and \(s+1/(1-s)\le1+7s\). These give the two admissible coefficient pairs \((1,7)\) and \((15/8,1)\). The second pair of squares uses the fixed-mass quota law instead. Its factor is \(4/27\) because the doubled cost bound \((16/27)h^3/M\) is evaluated at \(h=u/2,M=B/2\). The inequality \(2C\le(2/5)B\) follows by integrating the degree cap, so the sign of the squared correction is justified.

## Support terms and signed links

I checked `L128.Bound23.Lanes.support_charge` against the six archived ledgers. The hypothesis on the active interval implies membership of the support interval, with the original endpoints included. For a fixed ordered pair of distinct positions, the other six positions have their original independent sampling law. The edge indicator of the pair has expectation \(\rho\) and is independent of every statistic on the remaining positions, including on samples with vertex coincidences. This last assertion is about independent coordinates, not conditional sampling without replacement. The support multipliers have the prescribed sign, whereas each signed link vanishes by
\[
   (m-j)t B_j^m(t)=(j+1)(1-t)B_{j+1}^m(t).
\]
No division by \(t\) or \(1-t\) is necessary. For an objective, summing over ordered pairs gives \(56\rho\). The actual entries use unordered pairs and denominator 28, so the objective recovers its signed multiple of \(\rho\).

The independent check `verify_support_charges.py` reconstructs all 5,789 labelled six-position graphs by permutations of the 38 types. The table for the formal lookup is compared only after the actual isomorphisms have determined these labels. For each of the 410 hosts I enumerated all unordered pairs and checked all 32,800 entries of the doubled table. With \(l/T,h/T\) the support endpoints, the quadratic test is the sum of
\((TA_{ab}-l)(h-TA_{cd})\)
over pairs of disjoint unordered pairs in the indicated order. This independently supplies the factor \(28\cdot15=420\) before doubling. Taking the primitive vector and comparing the rational rates with the recorded weights checks 1,387,850 coordinates in three objectives, 1,078 guards and 304 links. The six inventories agree with the formal `support_inventory`. The command takes `--formal`, `--supplement` and `--archive` pointing to the formal project, supplemental reader directory and exact certificate ZIP. Its output is `SUPPORT_CHARGES.json`.

## Eliminating the sign of a conditional purchase

The formal entry `L128.Bound23.Price.Fork.prices` takes an actual one of the six programs. Expanding `Paid` gives the quantifiers over the original weighted graph, the assumption that every half costs at least \(23/1000\), and the closed support interval of that program. For every selected row it concludes that its signed value is nonnegative. It does not take a selected branch or any conditional expectation identity as an input. Both closed branches at \(d=0\) are valid. The partition input is discharged by `L128.Balance.partitions`.

I checked the following two mechanisms against the actual data.

* For the 114 rules on fourteen coordinates, the heavy retained form expands, in units of \(1/6000\), to
\[
  (6000p-276)X^2+552dXY+276d(1-2a)Y^2+
  12000dvXc+6000d(1-2a+d)vc^2.
\]
The two denominators in the paper have disappeared. The heavy gap uses \(322/6000=7b/3\), valid by the heavy profile. In the light form the scalar gap has coefficients \(1218/6000=59/200-4b\) and \(299/6000=13b/6\). The extra coefficient is \((6000\rho-1770)d\), nonnegative for \(d\le0,\rho\le59/200\). The auxiliary field \(q\) is a mean and need not be a probability. I reconstructed both matrices by evaluating these quadratic forms on the coordinate vectors and their pairwise sums. The 55 products of the first ten coordinates have 35 different degree-four exponents, yielding 20 exact cancellations. Forward elimination on the five input matrices and the two residuals per rule gave \(114(26+28)=6156\) positive pivots.
* For 22 policies on pairs of signatures, the independent mass bounds at the lower and upper ceilings follow from the positive margins \(10219/15625000\) and \(529/2500000\). I checked the marked supplies, all intersecting supports including their diagonals, and each required affine cover. The cubic quota uses \(4/27\) in doubled cost. A vanishing reserve forces zero imbalance on that branch. When two reserves occur, only the complementary factor must have known sign. The additional products in the two linear forms cancel after evaluation on a product law. Neither a sign assumption on their product nor a bound for arbitrary formal vectors is used. I reconstructed the binary choices from the 679 actions and exact rational factors. The diagonal compensation gives a nonnegative diagonal and diagonal dominance for the residual, so the two differences are positive semidefinite by \(2|xy|\le x^2+y^2\).

For every host I first fixed a four-element set of root positions, enumerated its labelled isomorphisms to a template and then considered the three unordered pair partitions of the free positions. Each pairing contributes eight orders by reversing its two pairs and exchanging them. The 410 aggregate entries thus correspond to independent free samples, with no restriction excluding coincidences in the underlying graph. The rate and every primitive coefficient were compared with the actual term records at their nodes. The six counts in order are \(390,0,1,12,12,0\), including the use of the third upper policy at the second node in C. The first upper endpoint vector in D has weights \(1235,222\) before primitive normalization. The independent computation covers 415 rows and 500,200 coordinates. Run `verify_branch_prices.py --archive … --supplement …` with the same two public sources to regenerate `BRANCH_PRICES.json`.

## Source closure and trust

The script `verify_bridges.py --formal … Accord.Main Curve.Main Fork.Main` checks source and object digests, the dependency graph and data keys against the recorded Lean 4.21.0 builds. In `PRICE_BRIDGES.json` the transitive closure has 621 modules. Its 155 directly reviewed modules split as 36 for the support calculation, 22 for the profiles and 97 for sign elimination. The calls to compiled Boolean verification in these three families occur in 58 finite branch batches. The imported source closure also contains 42 modules with such calls. Presence of an import does not imply use by a particular theorem. The following literal reports identify the trust base on the named declarations, with `Selection.Partitions` still abstract in the two applications that take it as a parameter. Its own formal realization uses compiled finite checks.

~~~text
'L128.Bound23.Lanes.support_inventory' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Bound23.Lanes.support_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Bound23.Lanes.support_charge' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Curve.selected' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Curve.profile_partitions' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Curve.Reserve.Scope.quota_partitions' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Curve.Reserve.normalized_law' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Curve.Reserve.gain' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Bound23.Price.Fork.prices' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'L128.Bound23.Price.Fork.lengths' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~
