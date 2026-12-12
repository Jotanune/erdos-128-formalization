# Independent check of the order-seven cut and the separation

The assertion checked here concerns a finite simple triangle-free graph
with nonnegative weights of total mass one. Each edge enters the energy
\(E\) once. Write \(J(A,H)=A^\top A_G H\). Thus \(J(H,H)=2E(H)\).
The proof first disposes of a neighbourhood of mass at least \(1/3\).
A subweight of that mass has no internal edges. On its complement the
two-column estimate gives cost \((2/3)^2/16=1/36\). The seven-position
test consequently needs only the case \(d_w(x)\le 1/3\) for every
vertex \(x\), including vertices of zero weight.

## Three columns

Fix three roots, allowing coincidences, and assign each remaining
vertex either to one of three independent pieces \(A_i\), each contained
in the neighbourhood of its own root, or to a residual piece \(H\).
Set \(a_i=|A_i|\), \(h=|H|\) and \(d_i=1-3a_i\). Then \(d_i\ge0\)
and \(\sum_i d_i=3h\). For \(h>0\) the columns
\(A_i+d_i H/(3h)\) are nonnegative, have mass exactly \(1/3\) and sum
to \(w\). The absence of such a partition of cost at most \(1/36\) gives

\[
 \sum_i \big(12d_i h J(A_i,H)+4d_i^2 E(H)\big)-h^2\ge0 .
\]

This is the energy of the columns, multiplied by \(36h^2\) and reduced
by \(h^2\). At \(h=0\) all \(d_i\) vanish and the polynomial equals zero.
The choice of weak sign at this endpoint causes no loss in the final
strict separation.

Each rule is activated only by adjacencies among the first three
positions, before either of the subsequent pairs is sampled.

|Root condition on \((a,b,c)\)|Neighbourhoods assigned, in decreasing priority|
|---|---|
|No edge| \(a\) |
|Edge \(ab\)| \(a,b\) |
|Edge \(ab\), neither \(ac\) nor \(bc\)| \(a,c,b\) |

Unassigned vertices go to \(H\). Repeated roots are harmless. The second
and third conditions overlap, and each makes a separate valid purchase.
The event of activation is never used as a divisor.

For an ordered edge test on positions four and five, the two orderings
of \(A_i,H\) have joint expected indicator \(2J(A_i,H)\). When both
positions are in \(H\), the doubled indicator in the code has expectation
\(4E(H)\). The last two independent labels give the remaining factors
\(d_i h,d_i^2,h^2\) respectively. This explains the coefficient six on
the first product. In a separate test the first six positions show a
five-leaf star or four common neighbours of a marked pair. Either
indicator multiplied by \(1-3{\bf1}_{a\sim t}\), with independent last
position \(t\), has nonnegative mean by the degree bound.

## Recalculation with unordered pairs

The accompanying script uses unordered pairs for the edge and its two
complementary positions. For labels \(s,t\) on the latter, the four-order
contribution is reduced by \(4[s=t=0]\), regardless of the edge. For
an edge with both labels zero the edge term is

\[
  8(3-3[s\ne0]-3[t\ne0]+9[s=t\ne0]).
\]

For an edge with exactly one nonzero label \(i\) it is
\(12((1-3[s=i])[t=0]+(1-3[t=i])[s=0])\).
All other edge terms vanish. The two degree tests count the orders
of five leaves or four common neighbours after fixing the omitted
position and the marked vertex or pair. Their multipliers are
\(6\cdot5448623422\) and \(30\cdot550535257\), respectively.
The three cut multipliers, in table order, are
\(6027862,4356505257,50180470434\). All are positive.

For each of 107 hosts, the independently recovered integer cost \(C_j\)
is identical to the table in the cut proof. For the Gram contribution
\(G_j\) see the separate Gram check. The largest value of

\[
 \frac{G_j}{3\,600\,000\,000\,000\,000}+
 \frac{C_j}{30\,240\,000\,000}
\]

is \(-174998209249931/175000000000000\), attained at index 5 with indices
starting at zero. This uses the exact target \(1/36\). A rounded objective
appearing in the historical search is irrelevant to this comparison.
The host probabilities are nonnegative with sum one. At least one host has
positive weight, so the weighted sum is strictly negative. The two
nonnegative expectations obtained by symmetrizing over all orderings
contradict that sign. The result is a partition of cost at most \(1/36\).

The script also checks 1,491 exact physical instances on four small
weighted graphs, including repeated positions and six cases of
zero residual mass. These checks test the bookkeeping. The conditional
expectation argument above applies to arbitrary finite graphs.

## Scope of the comparison

The published [Balogh–Clemen–Lidický paper](https://www.sciencedirect.com/science/article/pii/S0195669823001592)
proves equitable partition results. The historical
[preprint, Lemma 5.2](https://arxiv.org/abs/2203.15764v1)
treats a small independence number and states a strict improvement for
large ordinary graphs. The reconstruction here uses the degree condition
in the small-degree branch. Such a condition follows from the
independence condition since neighbourhoods are independent. The proof
only claims the non-strict target for the partition cost. Its integer
separation margin is a different quantity.

Run the following command and compare with the accompanying JSON,
which includes the signed numerators and input digests. The five
coefficients are checked directly against `Balance.Cuts.Tariffs` and
the two scales against `Balance.Receipt`. The physical calculation
reads no array of published cut columns.

```sh
python -I -S -B verify_balance_cut.py --formal path/to/formal
```
