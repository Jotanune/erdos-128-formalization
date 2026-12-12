# Finite bipartisation profile and balanced Petersen graph

Proof notes, 12 December 2026. All statements below use finite simple triangle-free graphs with real nonnegative capacities of total mass one. An edge contributes once. `beta` minimizes over capacities summing to one half, and `cut` takes the minimum internal cost over actual bipartitions. Vertex weights need not be positive. These notes describe the finite Lean proof separately from the article's proof for measurable kernels.

## Principal statements

Import `PetersenCurve.Identification`. The names below have prefix `L128.PetersenCurve`.

| Result | Scope |
|---|---|
| `extension_upper` | For `(√17−1)/8 ≤ r ≤ 1/2`, a cut budget `(1−r)(1/2−r)/2` implies `β≤r(1/2−r)/2`. |
| `finite_extension` | This implication is strict if `r<2/5`. |
| `upper` and `half` | The bound in terms of the budget and an actual attaining or cheaper physical half. |
| `Examples.rational` | For each rational parameter between `2/5` and `1/2` inclusive a finite graph attains the claimed cut cost, half cost and independence mass. |
| `finite_profile` | The supremum over all finite weighted graphs with cut cost at most `I` equals `(√(1+32I)−1)/8−I` for `0≤I≤3/100`. |
| `envelope` | Both the quadratic inequality and its linear tangent at the right endpoint. |
| `finite_endpoint`, `finite_petersen` and `balanced_values` | The constraints `i≤3/100` and `β≥1/50` hold exactly on balanced Petersen blow-ups on the positive support. They then force `i=3/100` and `β=1/50`. |

## Proof details specific to the finite version

The actual minimizing cut and the minimum over physical halves are attained. The proof uses the same trace in two withdrawals and two completions before averaging. Comparing the resulting tangent inequalities forces the cut weights and masses at equality. First variations between pairs of sites make the degrees constant on the positive part of each trace. They are taken with real occupancies, so no indivisibility issue occurs.

For the converse examples, the proof uses the even-parity four words and three pairs of classes, with a prescribed number of cyclic shifts between opposite classes. It verifies the cost against every competing allocation. Rational parameters approaching a given real parameter from above keep the cost admissible. This proves a supremum, without assuming that a finite graph achieves the bound for every irrational parameter.

For equality, fix one reference column and average only over the other reference site. The squared correlation in physical mass has an upper bound for each positive column. Subtract the contributions forced by the two neighbourhoods of an edge. What remains is entrywise nonnegative and has total at most `r²(5r−2)`. This proves strictness below `2/5`. At equality the residual vanishes pointwise on the positive support. Column equivalence or opposition is then detected by adjacency to one of the two ends of the edge. Three pairwise orthogonal pairs exhaust the large side.

For the final parity step we use the first two moments, equivalently a low-degree part of the Walsh calculation. Orient the pairs so that the words hitting at most one chosen class have total mass at least `1/5`. Reversing all three orientations exchanges these words with their complement. Buy `1/5` uniformly among them, along with the three chosen classes. The half costs strictly less than `1/50` if the word with zero hits has positive mass. With `k` the number of hits, the first two moments give zero weighted sum of `(k−1)(3−k)`. The remaining words have `k=1` or `3` and each has mass `1/10`. The lemma `identification` checks the bijection with the ten increasing pairs from `Fin 5` and disjointness of adjacency by kernel reduction. Push-forward of an arbitrary physical occupation proves the converse.

## Reproduction and limits

The entry module key is `10a23380b3a397eff37a73c79fc4afa1691639fafcfa198abbcc2e6e71e4358b`. The local closure contains 71 modules, including 32 under `PetersenCurve`. Lean 4.21.0 used one thread and at most 15.404 seconds per new module on the recorded build. A style linter suggested `simp` for one use of `simpa` in `Signs`. The recorded axioms have no compiled oracle and no assumed mathematical theorem. The literal main outputs include

~~~
'L128.PetersenCurve.finite_profile' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.PetersenCurve.finite_extension' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.PetersenCurve.finite_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.PetersenCurve.identification' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.PetersenCurve.finite_petersen' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

After compilation, run `python -I -S -B check_build.py path/to/formal` to validate the module keys, imported files, object digests and recorded axiom reports. The object tree may be given as a second argument. This part of the proof does not formalize the measurable graphon argument or the quantitative stability window.

## Correspondencia en español

La demostración finita comprende la fórmula óptima del supremo, la cota paramétrica estricta por debajo de `2/5`, las construcciones racionales, la tangente y la equivalencia del extremo con el grafo de Petersen equilibrado tras identificar gemelos y omitir los pesos nulos. Se usan grafos simples y pesos reales normalizados. La representación final por pares disjuntos de cinco símbolos se comprueba por reducción del núcleo. En lugar de desarrollar los ocho coeficientes de Walsh, basta orientar las tres parejas y usar una compra de masa `1/5` y los dos primeros momentos del número de incidencias. Ningún resultado de este bloque depende de evaluación compilada. El tratamiento medible y la ventana de estabilidad quedan fuera de estas firmas concretas.

