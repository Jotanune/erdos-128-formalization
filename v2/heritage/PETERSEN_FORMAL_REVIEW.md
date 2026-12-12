# Finite bipartisation profile

This is an internal mathematical and source audit. The reviewer worked from the graph definitions and the Lean files separately from the implementation of the formal proof. The review does not imply external peer review.

## Statement and domain

In the namespace `L128.PetersenCurve`, `costs I` ranges over finite simple triangle-free graphs with normalized real vertex weights, not just regular graphs or rational weights. Zero weights are admitted. The cut value is the infimum of the internal cost over actual bipartitions and the half value is the infimum over actual subweights of mass one half. Edge costs count unordered pairs once. Normalization excludes an empty vertex type. The half bound in the proof is obtained from that infimum on the feasible set. The minimum cut is attained because there are only finitely many sets.

The theorem `finite_profile` states that the supremum of these values is
\((\sqrt{1+32I}-1)/8-I\) for \(0\le I\le3/100\).
Neither the cost of a candidate cut nor an identity at the extremum is assumed in this statement. The upper bound is also proved for vertex types in arbitrary universes. The supremum ranges over types in the first universe, which includes representatives of all finite graphs.

## Reconstruction

Set \(r_*=(\sqrt{17}-1)/8\), \(t=1/2-r\), \(J=(1-r)t/2\), \(T=rt/2\).
Inverting \(J\) on \([2/5,1/2]\) gives \(r=1/2-(\sqrt{1+32J}-1)/4\). Then \(J-T=4(J+T)^2\). In particular the positive root gives the stated expression for \(T\). The cut proof applies throughout \([r_*,1/2]\), which extends beyond the interval used for inversion. The case \(r=1/2\) is separated before any division by \(t\).

For a nontrivial cut write \(x\le y=1-x\), \(h=1/2-x\). A trace of mass \(a\) across the cut is independent by triangle-freeness. When \(a\ge h\), the two choices taking part of the trace or the remainder of the large side and their two versions adjoining the small side imply a common bound for the large internal energy and the mixed expression. Eliminating the remainder gives the numerator \(2T(a(1/2-a)+(y-a)^2)\) with denominator \(1/2-a\). The denominator is positive under the assumed half lower bound. On taking the common tangent at \(a=y/2\), the remainder, after multiplication by the positive denominators, is \(8Th^2(a-y/2)^2\). The short trace branch is proved independently. Averaging the resulting linear inequality uses the crossing weight divided by \(x\), with no choice of a distinguished trace of that average mass.

The force argument uses independent completion on the smaller side after deleting its internal edges. The quantitative restriction \(3/8<x<1/2\) is derived for a cut under the extremal assumptions. It is not a premise of the upper bound. When the cost of the cut is at most \(J\) and every half costs at least \(T>0\), equality forces \(x=r\), crossing weight \(r(1-r)/2\), small internal weight zero, large internal weight \(J\), and half value \(T\). Weak inequalities are kept through this comparison. Passing to the attained minimizing cut gives `extension_upper`.

The strict extension deserves a separate check. For a fixed positive site \(u\) of the large side, write \(d(u,z)\) for the weighted signed correlation of the two incidence columns on the small side. The two independent pieces and their degree constraints follow by varying the weights in the extremizing halves. They are consequences of the equality assumptions. Summing the sign inequalities over the small reference site gives
\[
  \sum_z Y_z d(u,z)^2 \le r^2(1-r-4t).
\]
Since \(t>0\), some positive \(v\) on the large side is adjacent to \(u\). The two neighbourhoods are disjoint, have mass \(t\) each and consist of sites with correlation \(\pm r\) on the small side. Hence the sum is at least \(2tr^2\). Subtracting gives \(0\le r^2(5r-2)\), excluding \(r<2/5\). No zero-mass site is assigned a degree by an equality of weighted sums. This recovers `finite_extension`.

## Lower bound and independent examples

For rational \(2/5\le r<1/2\), write \(n/b=(1-r)/(6t)\) with integers \(n\ge b>0\). The four central words have capacities \(3n-b\) and each of the six wings has \(n\) vertices of capacity two, in units of \(1/[4(6n-b)]\). Offsets \(0,\ldots,b-1\) determine a regular bipartite graph between each pair. The two wing groups at each coordinate attach to complementary pairs of words. No site outside the pair is a common neighbour of its two ends. The formal minimization uses the regular link inequality and the least cost of the two complementary choices at each coordinate. It bounds every real feasible occupation and exhibits the matching cost. The definition `Attains` includes equality for the minimum cut and both inequalities for the independent mass. For irrational \(r\), rational parameters approaching from above give cuts within the prescribed budget, by monotonicity of \(J\). Only a supremum is needed. A single edge handles \(r=1/2\).

The independent check `python -I -S -B verify_profile_examples.py` uses exact convolution of the three least-cost tables after fixing the four central occupancies. A transfer between partial sites has nonpositive quadratic coefficient. Hence a minimizer can be taken with at most one partial site. The common integer denominator forces its occupancy to be integral in the chosen units. This justifies the discrete search even for real occupations. Enumerating all full assignments gives the cut and independence values separately.

| Order | Independent mass | Cut | Minimum half |
|---:|---:|---:|---:|
| 10 | 2/5 | 3/100 | 1/50 |
| 16 | 5/11 | 3/242 | 5/484 |
| 22 | 7/16 | 9/512 | 7/512 |
| 28 | 3/7 | 1/49 | 3/196 |
| 2 | 1/2 | 0 | 0 |

The examples are consistency tests. The proof for all rational parameters is `Examples.rational`. The profile and strict extension have no additional mathematical premises. Separate written arguments are needed for kernels on arbitrary probability spaces and the quantitative perturbation bounds.


## Endpoint and converse

At \(r=2/5\) all nonnegative terms in the correlation tail vanish on the positive support. A pole is an edge of the large side with both endpoints of positive weight. Its endpoints have opposite columns on the small side. A large-side column outside both neighbourhoods is orthogonal to the first pole column. A pair of opposite columns therefore has to be adjacent. Indeed one has correlation \(-2/5\), whereas a column meeting only the second endpoint would have correlation \(2/5\). This proves the equivalence in the large side. It rules out a hole inside a nominally complete interface.

The union of the two neighbourhoods of a pole has mass \(1/5\). Selecting a pole in a positive residual twice yields three mutually orthogonal directions. Their three pairs of classes are disjoint up to zero mass and cover the large side of mass \(3/5\). Each class has mass \(1/10\). Choose one class per pair. For a small-side vertex let \(k\) count the chosen classes it sees. Reversing all three choices replaces \(k\) by \(3-k\), so the small-side mass with \(k\le1\) may be taken to be at least \(1/5\). The three classes have no internal edges. Adjoining mass \(1/5\) proportionally from these small-side vertices costs at most \(1/50\), with strict improvement if \(k=0\) occurs on positive mass. Thus all positive words have \(k\ge1\).

Write \(J\) for the sum of the three products of distinct hit indicators. The pointwise identity \((k-1)(3-k)=3k-3-2J\), the three first moments \(1/5\), the three pair moments \(1/10\) and the mass \(2/5\) force its nonnegative left side to have mean zero. The surviving words have one or three hits. The all-ones class has mass \(1/10\) by any pair moment, and each remaining class has mass \(1/10\) by subtraction. This is equivalent to the parity step in the text. The independent script above verifies the decomposition on all eight words and checks all one hundred ordered incidences, including nonadjacency and loops, against disjointness of two-element subsets of five points.

In the opposite direction, pushing a subweight to the ten labels preserves both total mass and energy. Pulling back a labelled cut gives an upper bound on the minimum cut even if twins could be split. For the balanced model the profile argument then forces equality in both quantities. These steps justify both directions of the equivalence and exact values, with no restriction on the graph away from the support.

## Scope of verification

The three formal roots are PetersenCurve.Identification, PetersenCurve.Optimal and PetersenCurve.Correlation. The accompanying JSON records a recheck of all 71 local modules, including 32 in that namespace. None uses compiled Boolean evaluation. The literal checks of the three main conclusions read

~~~text
'L128.PetersenCurve.finite_profile' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.PetersenCurve.finite_extension' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.PetersenCurve.finite_petersen' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Rebuild the formal sources, then run the following checks, replacing FORMAL by the directory containing src, obj and receipts.

~~~text
python -I -S -B verify_bridges.py --formal FORMAL PetersenCurve.Identification PetersenCurve.Optimal PetersenCurve.Correlation
python -I -S -B verify_profile_examples.py
~~~

Internal finding favorable for the finite profile, strict extension and endpoint characterization. The finite quantitative estimates were checked in a separate extension. See PETERSEN_STABILITY.md for the two domains of the parameter inequality and the wider endpoint classification. The general kernel results remain written proofs.

