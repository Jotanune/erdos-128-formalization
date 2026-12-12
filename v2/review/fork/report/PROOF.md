# Two-branch inequalities in the certificate for $23/1000$

12 December 2026. Construction and verification note by the formalization team. This is an internal record. Independent review of this component belongs to the integrator.

## Mathematical scope

The entry point is `L128.Bound23.Price.Fork.prices` in `Fork.Main`. In each of the six specified programs it proves every selected signed price nonnegative under the original assumptions of an arbitrary finite simple triangle-free graph, real normalized nonnegative weights, absence of a physical half of cost below $23/1000$, and density in the closed support interval. The only separate mathematical input in this component is `L128.Selection.Partitions`. Its use is through the selection lemmas for exact mass. The statement of this component does not assume the price identities, nonnegativity of any dual variables represented as real numbers, or the absence of errors in the reader.

The filter uses group 4. In order A through F, the counts in `Fork.lengths` are 390, 0, 1, 12, 12 and 0, totalling 415. The indices are 2842 through 3231 in A, 21 in C, and 1187 through 1198 in each of D and E. Distinct indices in different programs refer to their own original records. The result requires the other groups and the interval cover before it can enter a universal theorem.

## Physical construction

The four roots are sampled with replacement. All cases of ordered free positions, including repeated physical vertices, are allowed by `Stamp.quartic`. A stamp checks an unordered pair of signatures and its edge bit, preserving both orders and the diagonal. Every physically attainable pair has a valid entry. The dense table has dimension 57 for the path, 67 for the star and 81 for the path of length two with an isolated vertex. The original paper draft which listed only the path and dimension 57 would have omitted four of the sixteen policies used in A. The correction specifies all three templates.

The first 342 appearances in A use 114 matrices on fourteen variables at three nodes. Real purchases in `Buy.side` respect the entire simplex. The marked part occupies a single neighbourhood. The four linear coordinates include an unrestricted signed field. The first ten lifted coordinates are their quadratic monomials. Both branches use positive multiples of squares of linear combinations. The twenty equalities between quartics of the same multidegree are proved as identities on physical data. Both signs work at zero imbalance. The projection accounts for the two orders in every polarization and both signs of the original ledger.

The remaining 73 appearances use sixteen policies at three nodes in A, six at two nodes each in D and E, and the second node of the third upper policy in C. There are 549 and 130 actions in the two distinct sets of policies. A reserve of weight $r/2$ admits a purchase or removal of weight $|d|/2$ on the applicable side. `Stock.cubic` treats $r=0$ separately. For positive $r$ it charges the correct signed field in the selection theorem. Independent reserves and proportional filling have their own proofs. In paired reserves the unused factor has the required sign. The product of the two adjusted masses is not assumed nonnegative. The opposite polarizations in the auxiliary field cancel as scalars. All denominator clearings are checked by multiplication back into integers. Both branch matrices are majorized by explicit Gram squares and a symmetric diagonally dominant remainder.

## Enumeration and trust

`project` turns nonnegative conditional expectations into a sum over all 410 hosts using one shared certified histogram of the $8!$ permutations. No conditioning probability is divided out. `Ticket.sound` identifies the actual signed cell read by the host sum with a nonnegative multiple of the projected entry after positive integer scaling. It keeps both endpoint nodes on a closed interval and uses nonnegativity of the Bernstein basis. The nonsymmetric activation on D has weights $(1235,222)$ on its first row and $(0,1)$ on its second. C uses $(0,1)$ for its single reused price.

Run `python -B emit_fork_chain.py archive.zip` and `python -B emit_fork_joint.py archive.zip` from the source distribution's `formal` directory with the public $23/1000$ certificate archive. Both emitters read fixed digests and use integer and rational operations. The second reconstructs the matrix and a fresh projection on each original host to match all 22 primitive hashes. Neither emitter contributes a theorem to Lean. The readers produce terms built from literals and constructors, with packings for dense matrices. Earlier unpacked constructors for a policy of dimension 81 exceeded the per-module time budget. Packing rows resolved the timeout with identical input bytes.

There are 29 batch checks for each family. Kernel-only reduction of one representative batch per family exceeded 50 seconds in both trials. The 58 complete finite computations therefore use compiled Boolean evaluation. The supporting permutation histogram already uses the same trust extension. Analytical identities and theorems connecting an accepted computation to the original graph are proved in Lean. No solver or privately held input is required to replay the batches. The check script audits the local proof closure, recorded input and object hashes, literal axiom outputs and compiler status after replay. It requires the standard Lean environment pinned by the release.


## Build evidence

The checked build used Lean 4.21.0, commit 6741444a63ee, in one thread per module. The closure comprises 585 local modules including 97 in this component. The component receipts give 1133.92066 seconds summed over the final builds and a maximum of 25.43629 seconds. The 58 data payloads occupy 9579906 bytes. Times and object digests refer to this run. Rebuilds can differ in elapsed times and implementation-specific serialization.

```text
'L128.Bound23.Price.Fork.prices' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'L128.Bound23.Price.Fork.lengths' depends on axioms: [propext, Classical.choice, Quot.sound]
```

