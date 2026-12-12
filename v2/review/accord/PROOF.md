# Physical law of the support and signed link rows

12 December 2026. Author's account of the supplementary formal proof, subject to independent review. The initial local build passed for 36 modules using a single thread, at most 18.658 seconds per module. The first compilation receipts accompany this note. Paths in commands are relative to the formal source distribution.

The proof is `L128.Bound23.Lanes.support_charge` in `Accord.Main`. Its arguments are a finite simple triangle-free graph, normalized nonnegative real weights, membership of the program in the six concrete ledgers and membership of the actual graph density in that program's closed exclusion interval. The conclusion compares the objective $a\rho$ to the sum of all ledger entries with group less than three. The group counts are certified by `support_counts`. They are 3 nonzero objectives, 1078 nonnegative support inequalities and 304 signed links. The proof leaves the Gram and priced sums to their respective formal arguments.

For each tagged function of the complementary six positions, multiply by either one or the edge indicator on the deleted ordered pair. Exchangeability and independence give the factorization of their expectations, even for coincident sampled vertices. The function can be arbitrary, so the hash used to classify six slots need not be assumed injective. For the 410 hosts the two histogram columns for every tag are identified with explicit arrays by the kernel. Two extra tags count all pairs and a weighted pair statistic respectively. The equalities checked at every host give expected values $56\rho$ and $840\rho^2$.

For a common denominator $T$ of the support bounds $l,h$, the elementary columns have expectations $T(\rho-l)M$ and $T(\rho-h)M$. Here $M$ is an expected nonnegative count. The sign of the latter column is reversed for the upper guard. For a signed link their consecutive node contributions cancel by the Bernstein identity, without division by a vanishing node probability. The quadratic source has expectation $840T^2(\rho-l)(h-\rho)$. The objective has divisor $28$ on unordered edges.

The Lean comparison uses 416-bit lanes guarded against carry and borrows. Each raw primitive is multiplied by a positive integral witness and compared with the relevant difference in all 410 cells of every node. The same `Term` objects and their original signs and multipliers enter the independently rounded sum in `Bound23.SumAll`. A witness cannot impose a new physical price. The kernel checks the source, sign and scale relations, including the sum of the signed objective factors. Data generation uses

```sh
python -I -S -B emit_accord.py EXTRACTED_CERTIFICATES
python -I -S -B emit_accord_rows.py EXTRACTED_CERTIFICATES SUPPLEMENT
bash replay.sh Accord.Main
```

The ordinary ledger and host data must be present already. For verification of the released sources only the final command is needed, with the Lean and Mathlib paths as in the main instructions. The board digest is `a843c7c826377c1bb19f71afa38e0f638f114107af0269788c9363db50d50895`. Malformed witness generation cannot change the conclusion without also changing the theorem or one of its dependencies. The final axiom output reads

```text
'L128.Bound23.Lanes.support_inventory' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Bound23.Lanes.support_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Bound23.Lanes.support_charge' depends on axioms: [propext, Classical.choice, Quot.sound]
```
