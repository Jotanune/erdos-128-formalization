# Physical order-seven prices for a three-way partition

12 December 2026. Construction note. The balanced partition theorems and the rooted cuts are due to József Balogh, Felix Christian Clemen and Bernard Lidický, [10 problems for partitions of triangle-free graphs](https://doi.org/10.1016/j.ejc.2023.103841). The numbering (15), (18), (22), (26) used here refers to [§5 of their preprint](https://arxiv.org/pdf/2203.15764v1). The certificate below targets fractional columns with real nonnegative weights. It does not claim their stability or equality results. Its inputs are a triangle-free simple graph, nonnegative weights of total mass one, all weighted degrees at most $1/3$, and the negation of the existence of three fractional columns of mass $1/3$ with sum of edge costs at most $1/36$.

## The physical calculation

Set $p(f)=2E(f)$ and $e(f,g)=\sum_{x,y}f(x)g(y)\mathbf1_{xy\in E}$, where $E$ counts an undirected edge once. Fix three ordered roots $a,b,c$. Use each applicable row of this table.

| Activation | Initial independent sets in order |
|---|---|
| No edge among $a,b,c$ | $N(a),\varnothing,\varnothing$ |
| $ab$ is an edge | $N(a),N(b)\setminus N(a),\varnothing$ |
| $ab$ is the only edge | $N(a),N(b)\setminus(N(c)\cup N(a)),N(c)\setminus N(a)$ |

The vertex sets in every row are pairwise disjoint. On an edge $ab$, triangle-freeness already gives $N(a)\cap N(b)=\varnothing$. Each initial class is contained in one neighbourhood and hence has mass at most $1/3$. Denote its weight by $A_i$. Write $H=w-\sum_i A_i$, $r=|H|$, $m_i=1-3|A_i|$. Then $m_i\ge0$ and $\sum_i m_i=3r$. If $r>0$, the three columns $A_i+m_iH/(3r)$ have mass $1/3$ each and sum pointwise to $w$. Multiply their combined energy in excess of $1/36$ by $36r^2$. The resulting inequality is
\[
  \sum_{i=1}^{3}\big(12\,e(A_i,H)m_i r+2p(H)m_i^2\big)-r^2\ \ge 0 .
\]
When $r=0$, all three $m_i$ vanish, so this polynomial still evaluates to zero. This argument proves all three energy tests and uses no approximate equipartition or limiting step.

Take four further positions $x,y,z,t$ independently from $w$. Conditional on a root tuple, let $a_i(u)$ be the membership bit of class $i$, and $h(u)$ the bit of the remainder. For each column $i$, the symmetric expression
\[
 P_i(x,y)=\mathbf1_{xy\in E}\big(a_i(x)h(y)+h(x)a_i(y)\big)
\]
has conditional expectation $2e(A_i,H)$. Put $P_0(x,y)=2\mathbf1_{xy\in E}h(x)h(y)$. The integer variable
\[
 \sum_i \left[6P_i(x,y)(1-3a_i(z))h(t)
       +P_0(x,y)(1-3a_i(z))(1-3a_i(t))\right]-h(z)h(t)
\]
has exactly the required expectation. Its construction is in `Third.lean`, `Mark.lean` and `Moments.lean`. The activations in `Tariffs.lean` depend only on $a,b,c$. Coincident vertices in sampled positions are allowed. The test on the edge ignores the third root. The activation for the single-root construction uses the entire triple.

## Degree tests and normalization

A separate sample conditions on the first six positions $a,b,c,x,y,z$. For a seventh position $t$, the remaining variable $1-3\mathbf1_{at\in E}$ has conditional expectation $1-3D_a$. Its two activation patterns are a star with centre $a$ and five leaves, and the complete bipartite graph with parts $\{a,b\}$ and $\{c,x,y,z\}$. In the second pattern, fixing $b$ as the second root accounts for one of five choices of that root among the other five positions. In both patterns triangle-freeness forces all the required nonedges. Multiplication by the respective nonnegative indicators preserves nonnegativity in expectation.

The first two entries of this list are the two degree tests, including the factor five for the second. The last three are the energy tests in the order displayed above. Their multipliers are
\[
 6\cdot5448623422,\quad 6\cdot550535257,\quad
 6027862,\quad 3\cdot1452168419,\quad 3\cdot16726823478 .
\]
The three clearings of denominators are in factors $6,2,2$ relative to the original cut columns when their density threshold is set to $1/18$. The integer host totals use all $7!=5040$ permutations, with no division by the number of ordered samples realizing a root. Their combined comparison scale is $30240\cdot10^6$.

For historical identification, the column numbers of the original floating-point array are respectively $(21,14),(21,71),(21,112),(20,3),(20,4)$. A second instance of the fourth base constraint occurs at $(21,120)$. Matching the rounded historical column values was a separate diagnostic and plays no role in the Lean theorem. I enumerated all 111 rooted six-site classes for the two degree activations. The second-best matches differed on at least one host by more than $1/4$. For the three cut comparisons I used the historical finite decimal $0.0553555555$ in that diagnostic only. Across all 535 entries the largest absolute discrepancy from the historical numbers was $19/210000000000000000$. The exact proof uses the polynomial above with $1/18$, so no decimal approximation enters any sign test. The original source archive checked for this comparison had SHA-256 `acfe0d1b33f36e5b173a74eef6208f5ed77fb99c698b73be2f0b9dd2b4cc6e22`.

## Formal interfaces

`Balance.Cuts.Permute` transfers the expected value from the seven iid positions to the symmetrized sums on the 107 representatives. The list of 5040 permutation codes is verified by inverse maps, strict ordering and cardinality. The proofs of transfer, the graph chart and the physics apply with zero weights and with repeated sample values. The theorem `L128.Balance.Cuts.paid` concerns these five terms alone. A separate Gram argument and a strictly negative comparison on every host are needed to obtain the weighted three-column theorem.

The data table is regenerated by `emit_balance_cuts.py` using only the project's order-seven book. `emit_balance_cuts_codes.py` regenerates the permutations and `emit_balance_cuts_build.py` regenerates the covering modules. The Lean proof checks every integer price rather than trusting a Python test. The finite profiles in this note are part of an internal formalization, with no claim of external peer review.


## Arithmetic cross-check

Run `python -I -S -B recount.py <formal>`. The script uses a different summation order. For the degree tests, fix the root and the last position. The star has $5!$ orders of its leaves. Fixing the root's partner in the second test leaves $4!$ ways to order its four leaves and five slots for that partner. For the energy tests, fix three ordered roots. Choose the unordered pair $\{x,y\}$ from the other four positions, and write $\{z,t\}$ for its complement. The two orientations of each pair give four terms. If $x,y$ form an edge, writing $q_s=1-3a_i(s)$, the contribution before subtracting the threshold in column $i$ is $8q_zq_t$ when both $x,y$ belong to the remainder, and $12(q_zh(t)+q_th(z))$ if precisely one belongs to the remainder and the other to class $i$. Otherwise that contribution is zero. Subtract $4h(z)h(t)$ once per unordered pair.

This recount agrees on all 107 integers. The five individual charges are nonzero on 7, 7, 106, 97 and 67 hosts respectively. Omitting the five slots for the second root changes seven charges. The historical comparison in `recount.json` runs only if the optional extraction of the five old columns is present. It is not needed for the recount.

To examine the receipt chain of an existing build run `python -I -S -B check.py <formal>`. If objects and receipts live below a separate root, supply it as a second argument. This inspects local module dependencies, source and object hashes, compiler version, the use of kernel reduction in every tally and the literal axiom outputs. Timing and local object hashes can vary in a later build. The archived scope concerns precisely the listed sources and their data dependencies.


## Recorded build

With Lean 4.21.0, build `Balance.Cuts.First` and then `Balance.Cuts.Main` to keep the separate batches within budget. The 107 host checks cover the intervals $[0,54)$ and $[54,107)$. All use `decide +kernel`. The 107 one-thread receipts total 2673.37026 seconds. The 117 source modules in this component took 2716.18709 seconds in aggregate across batches and the largest individual time was 29.38605 seconds. Including imports there are 146 local dependencies and entry points. None of these 146 uses `Lean.ofReduceBool`. The separate Gram contribution has its own verification record and uses compiled evaluation for three large checks. Its trust base must be included when citing the full partition theorem.

The archived entry source has SHA-256 `e299190e87bc23aa983085c64d2ae044bf6fb632777e65e6446d3816c6b23715`. See `receipts.json` for the individual outputs and dependencies.

```text
'L128.Balance.Cuts.exhaustive' depends on axioms: [propext]
'L128.Balance.Cuts.degree_nn' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Balance.Cuts.gated_nn' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Balance.Cuts.physical' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Balance.Cuts.transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Balance.Cuts.all_hosts' depends on axioms: [propext, Quot.sound]
'L128.Balance.Cuts.paid' depends on axioms: [propext, Classical.choice, Quot.sound]
```

