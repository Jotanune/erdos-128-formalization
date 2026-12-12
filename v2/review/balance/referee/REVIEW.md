# Internal assessment of the partition argument

12 December 2026. This review concerns the reciprocal-degree proof, the seven-position Gram proof, the integer comparison, and rounding to a balanced partition. The author of this review wrote the separate five cut and degree tests in `Balance.Cuts`. Their reconstruction is documented separately and is excluded from the independent verdict here. The shared permutation list and order-seven book were each cross-checked from scratch. This is a technical review within the project, assisted by AI.

## Two equal columns

I verified the selection of a positive-weight centre without discarding isolated vertices. Let $D_i=\sum_{j\sim i}w_j$, $\rho=\sum_iw_iD_i$ and $U_i=\sum_{j\sim i:D_j>0}w_j/D_j$. Summing first over $i$ gives $\sum_i w_iU_i=\sum_{j:D_j>0}w_j\le1$. For $g_i=1+(15/2)(D_i-\rho)$ the corresponding weighted average equals one. Hence some $i$ with $w_i>0$ has $U_i\le g_i$. An isolated positive-weight site contributes zero to the first sum and is correctly allowed in the averaging argument. When $\rho\ge1/4$, $g_i\ge0$ forces $d=D_i\ge7/60>1/10$.

Write $T=\sum_{j\sim i}w_jD_j$. Every neighbour of $i$ has degree at least $w_i>0$, so $T\ge w_i d>0$. Cauchy gives $d^2\le TU_i\le Tg_i$. For $d\in[1/10,1/2]$, put $W=1-2d+2d^2$ and $S=(4\rho-1)(1-2d)+(8\rho-1)d^2$. The identity underlying the proof is
\[
480W(8d^3-g_iS)=
\big(30W(4\rho-1)+15d^2-(60d-7)W\big)^2+(3d-1)^2\Delta(d).
\]
The quartic $\Delta$ has Bernstein coefficients $551/100,4297/100,12473/300,769/20,119/4$ on this interval. In particular $0<g_i$ and $S\le8dT$. For $p=(1/2-d)/(1-d)$, multiplying the excess of the two-column energy over $1/16$ by $16(1-d)^2$ gives $S-8dT$. The independence of the neighbourhood is used to identify $T$ with the crossing energy. I checked the identity on a rational interpolation grid large enough in each variable and tested both endpoints explicitly.

For $\rho\le1/4$ the two equal fractional copies have combined cost $\rho/4$. For $d\ge1/2$ one may take mass $1/2$ inside the neighbourhood. Weighted Mantel bounds the energy of the remaining half by $1/16$. The three-column large-degree case uses a selection of mass $1/3$ inside the neighbourhood and the two-column estimate on the complement, giving $(2/3)^2/16=1/36$. This argument works even if the vertex with large degree has weight zero. No inference about the maximum degree outside the support of a weight obtained by peeling is needed here.

## The signed Gram sums

The order-seven check is an exact reconstruction of a certificate based on the flag method in [Balogh, Clemen and Lidický](https://doi.org/10.1016/j.ejc.2023.103841), Lemma 5.2 of [the preprint](https://arxiv.org/pdf/2203.15764v1). Numerical optimization is unnecessary for verification. The supplied factors define the exact matrices used. A small difference from an earlier floating-point matrix would therefore be harmless provided the final signed entries are strictly negative.

I rebuilt all seven-site triangle-free labelled graphs by adjoining one vertex with an independent neighbourhood at a time. This gives 133501 graphs. The 107 representatives have disjoint orbits covering this set exactly. I decoded the 18 integer matrix blocks from their payloads, checked all 8609 signed entries against dot products and recovered the column multisets of the plaintext factors. No positive definiteness is needed. A singular Gram matrix still has nonnegative quadratic form.

Fix the ordered roots and draw two independent extensions conditionally on that tuple. Applying the same deterministic tag to each extension makes a matrix entry the scalar product of two vectors with independent draws from a common law. Its conditional mean is the squared norm of the mean vector. An unlisted root pattern contributes zero. The roots and all extension positions are independent samples with replacement from the original weights. This argument allows repeated vertices in the root tuple and collisions between extensions. Symmetrizing the positions permutes the same physical tuple law. It does not impose injectivity on its values.

To audit the 107 projected totals I used a different count from the Lean enumeration. For each of $r=1,3,5$ ordered roots on the seven-site representative set $k=(7-r)/2$. Partition the unused positions into two unordered wings, always including the least unused position in the first. I verified constancy of each coordinate under all permutations within its wing. Each ordered root choice and unordered split then has multiplicity $2(k!)^2$, even if the two flags agree. This method gives all 107 archived integers. Deliberately deleting one order for unequal coordinates breaks the final strict comparison on 93 hosts.

For the comparison, let $G_j$ be the signed Gram totals and $T_j$ the separate integer charges from the five cut and degree tests. The smallest value of
\[
-\frac{G_j}{36\cdot10^{14}}-\frac{T_j}{30240\cdot10^6}
\]
is $174998209249931/175000000000000$ at index 5, with indexing from zero. The same positive denominators occur in the cross multiplication in `Balance.Receipt`. This gap is measured in units of the separating functional and cannot be subtracted from the edge-cost claim. The weight of each orbit is nonnegative and their sum is one. Hence it suffices to have strict negativity on each orbit, without requiring the graph law to assign positive mass to all 107.

## Rounding and the logical interface

For an integral number $N/j$ of sites per column, multiply fractional columns for uniform weight $1/N$ by $N$. The site sums are now one, the column sums are integers and the energy is multiplied by $N^2$. A fractional entry in any row or column forces a second fractional entry in the same row or column. Otherwise the integer sum would differ from an integer by a number strictly between zero and one.

Given a fractional site $x$ shared by columns $a,b$, choose fractional partners $y$ in $b$ and $z$ in $a$. If $a$ uses $y$ or $b$ uses $z$, there is an alternating four-cycle. Otherwise $y$ and $z$ are distinct and have partners in the unique remaining column. This gives a six-cycle. The argument only needs feasibility for the current number of columns, at most three. I checked the 56 possible local support patterns for $j=2,3$ with distinct named first columns and at least two occupied columns at each partner.

Along either orientation each affected column has a perturbation $e_u-e_v$. Its energy is zero or minus one in the once-per-edge convention. Taking the orientation whose total first derivative is nonpositive makes every feasible positive step in that orientation nonincreasing in total cost. The minimum entry at the decreasing positions is positive and makes at least one entry vanish. Existing zero positions remain zero. Row and column sums are preserved, and the number of positive entries strictly decreases. This proves termination and covers ties and already integral solutions. The final discrete assignment has exactly the required sizes.

`Balance.plug` takes the weighted three-column theorem as its sole mathematical premise and returns the precise unweighted statement `Selection.Partitions`. Its cutoff is one and divisibility remains a hypothesis. This is an existence-and-cost result. It does not assert the equality classifications of the original partition theorems. Any claim of full discharge must point to the instance supplying the three-column theorem and to the final use of that instance. The two-column proof uses elementary lemmas on cuts and Bernstein polynomials, without calling the selection conclusion.


## Dependency audit and disposition

The first recursive receipt check rejected `Balance.Receipt`. Its source had been compiled against an older `Balance.Gram.Blocks` with key `1e9644d5e5c0de7d0d02d0440de1c2ec52ed2ae69eee5ec9b23666a2c032662b`. After rebuilding the comparison against the live key `74d6952eb3a9dc037ff1474dd792ba3614f2998d55e2313ae091370c6a4a6045` at 14:03:53 UTC the dependency check succeeded. Both the source and object of the comparison retained their SHA-256 values. The recorded dependency key changed, as expected. This was an invalidated receipt, with no change in a mathematical inequality.

With the formal directory as the first argument, run `python -I -S -B independent.py <formal>` and `python -I -S -B check_build.py <formal>`. The latter expects a local build and optionally takes a second argument, the path to its separate object and receipt root. The archived results are `independent.json` and `build.json`. The review covered 90 local modules transitively under the three entry points, including 21 partition modules outside the five-test construction. The 21 receipts record 85.64711 seconds in aggregate with one thread per module. The slowest of these took 12.90135 seconds. Local source, object, receipt dependencies and data-file hashes were examined. These are checks on a recorded build. External libraries are identified by the parent distribution.

Three modules in this dependency closure use compiled Boolean evaluation. `Balance.Gram.Factored` checks the 18 integer matrix factorizations. `Balance.Gram.Batch1` and `Balance.Gram.Batch2` verify the host sums at indices 0–31 and 32–106, respectively. Their use of `Lean.ofReduceBool` means the Lean compiler and runtime enter the trust base for those finite checks. The independent enumeration gives the same results. The separate comparison of all 107 final signs uses kernel reduction. Literal outputs from the reviewed build follow.

```text
'L128.Balance.Gram.paid' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'L128.Balance.integral_columns' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Balance.plug' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Balance.signs' depends on axioms: [propext]
'L128.Balance.conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Verdict.** I find the reviewed components mathematically valid with the computational qualifications above. The composition still has to supply the correctly typed five-test inequality and then apply `Balance.plug`. This internal inspection does not certify any subsequent use in a proof about sparse halves.

