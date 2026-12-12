# The quantitative Petersen window for finite weighted graphs

Formal proof notes, 12 December 2026. This is the author's proof record. The separate internal review is the place to look for an independent assessment. The window complements the finite profile and equality classification in `PetersenCurve.Identification`.

## Statements

The entry module is `PetersenStability.Main`. All three theorems below are in `L128.PetersenStability`. Their exact Lean signatures and the outputs of `#print axioms` appear under `receipts.PetersenStability.Main.output` in `build.json`.

Let G be any finite simple triangle-free graph, with real weights w ≥ 0 summing to one. Each edge contributes once to energy. The minimum β is taken over real occupations between 0 and w of mass exactly 1/2. Write i for the minimum sum of the energies on the two sides of an actual cut. The ordered distance d₁ is the infimum of the expected absolute discrepancy of adjacencies over couplings of w and the ten uniform Petersen classes. Use two independent draws from the coupling. Put η = 2/100000000000000.

| Lean declaration | Exact assertion beyond the common assumptions |
|---|---|
| `finite_window` | If i ≤ 3/100 + η then β ≤ 1/50 − min(η, d₁/6000). |
| `finite_lambda` | If (i ≤ 3/100 + η and β ≥ 1/50 − η) **or** d₁ ≤ 1/100000000, then for every 0 ≤ λ ≤ 1/4 one has β − λi ≤ 1/50 − 3λ/100 − d₁/6000. |
| `finite_equality` | Under i ≤ 3/100 + η, equality β = 1/50 holds exactly when the ten fibres each have mass 1/10 and, on positive vertices, adjacency is disjointness of the corresponding two-element subsets of five symbols. |

The distance alternative of the second theorem requires neither of the scalar inequalities. Zero capacities are permitted. The classification imposes no adjacency restriction at a vertex of mass zero. The finite proof concerns a binary adjacency matrix. The article's arguments for general measurable kernels with nonbinary intensities are outside these declarations.

## Reading the proof

In `Erdos128.Definitions`, `PhysicalHalf` requires the exact mass, and `energy` divides the ordered sum by two. The minimum is attained by `Bound23.Minimum`. In `PetersenCurve.Base`, `ordered` exhibits a true minimum cut of oriented side masses. The only import into this proof from the universal bound is its module of definitions and attainment. The numerical bound 23/1000 is never a premise.

The following paths are relative to the source directory `PetersenStability`. Intermediate objects are constructed in the proof from G and w.

* `Side` through `Concentration` prove quantitative stability of the cut parameters via the four comparison occupations of the profile proof, trace and residual estimates, and column variations. For example, with smaller mass x and 0 ≤ ε ≤ η, the assumptions on the cut and on β give 2/5 − 35ε ≤ x ≤ 2/5 + 150ε. All averages are with respect to the original real weights.
* `Gamma`, `Packing`, `Three`, `Six`, `Encoding`, `Walsh`, `Spectrum` and `Recognize` recover the ten classes. The squared correlation bound is 167/500 times the square of the large-side mass. A maximal separated set has exactly three members. Each gives two classes of columns, corresponding to the two signs. The smaller side is encoded by three bits. Four words of the heavier parity give the remaining four classes. The final accounting gives unassigned mass at most 17000000ε and ordered missing contacts at most 160000ε. In particular at ε = η the first quantity plus 25 times the second is at most 1/2000000.
* `Metric` supplies the second entrance to the argument. `edit_box` expands the ordered discrepancy into the double average of the absolute difference. The uniform product coupling proves that the feasible set is nonempty. If d₁ ≤ 10⁻⁸, a coupling of cost less than 2·10⁻⁸ exists by the infimum property. Its ten possibly fractional fibres satisfy the same conditions `Seed` as in `recognize`. No minimum-coupling oracle is required.
* `Assignment` and `Move` reassign a vertex to a class when its total missing contact to the three required classes is at most 1/25. Triangle-freeness and the missing-pair bound give uniqueness and prohibit wrong edges on assigned sites. With unassigned mass s, deviations a from 1/10, A = Σ|a|, R = A+s, and D the unordered missing mass, `Budget` and `Coupling` give R ≤ 203/2000000 and d₁ ≤ R+2D.
* `Stars` through `StarCut` handle the cut. For i ≤ 3/100 a minimum cut agrees on assigned positive vertices with a star and its complement, up to swapping sides. Coordinatewise affine interpolation shows that a near-minimal mixed cut has a minimizing majority pattern. Moving a positive off-pattern vertex would contradict local minimality. For i ≥ 3/100 the bound at λ = 0 already implies the desired penalized bound, so the Lean proof needs no assertion about the form of a minimum cut in that case.
* `Views`, `Rates`, `Activation`, `Price1` through `Price4` and `Hinge` verify the sixty masks and the two laws with denominator 2400. There are 5 × 2 × 2 × 15 = 300 tests for a distinguished star, an endpoint of the λ interval, a colour and a containing independent support. Each test checks the coefficients of a linear minorant. `offshore` proves its validity for arbitrary real contacts in the corresponding unit box. The finite calculations use kernel reduction.
* `Votes`, `Tilt` and `Tariffs` perturb the law on the threshold-one masks. The signed deviation uses the convention +1 at zero mass deviation. Its centred values sum to zero and their absolute values sum to at most ten. The resulting total variation loss is at most 3/200. `Outsider` and `Pointwise` then price the actual contacts of each unassigned vertex. At most 201/200000 of total contact is discarded by thresholding and clipping, giving the required gain 3/5000 above the baseline price.
* `Stripe` through `StarBound` count unordered energies and ordered missing contacts separately. `Trial` through `Payment` restore the physical mass. For every prescribed mask there is a threshold class on the required side. Proportional withdrawal or addition on that class keeps every occupancy feasible and preserves the exact half mass. The quadratic term along the correction direction vanishes because the class is independent.
* `Payout` and `Tight` complete the finite argument. For a convenient implementation by finite sums, the formal proof uses the coarser quadratic allowance 9R²/8 + 11RD. In particular one may bound the loss of contacts in a single row by the full ordered missing mass 2D and bound a quadratic form in absolute deviations by A²/2. The allowance is still paid by the strict numerical slack at R ≤ 203/2000000. The proved gain remains R/6000 + D/15, which dominates d₁/6000. Equality at λ = 0 forces R = D = 0. A star cut then has cost at most 3/100 and the exact endpoint classification applies.

## Receipt and reproduction

The key of `PetersenStability.Main` is `0a26073ad861d8fd181afc635cdd1f1cbcedcdd79e4f45a28887ead3a0422b33`. The source SHA-256 is `9e3293f114f2005e16e540d4947c3c68adf67bcad537d801dcf90b73c98a525a`. On the recorded build Lean 4.21.0 used one thread, the 87 stability modules totalled 461.8655 seconds, and the longest took 17.71467 seconds. The local transitive closure contains 158 modules including the 71 already used for the finite profile. The recorded build has seven style diagnostics in five of the 87 stability modules concerning unused section variables, an unused binder and a redundant tactic. No error was accepted. There is no compiled decision oracle, custom mathematical axiom, assumed validity of a row or numerical optimization step in these theorems.

~~~text
'L128.PetersenStability.finite_lambda' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.PetersenStability.finite_window' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.PetersenStability.finite_equality' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

After compilation with the distribution's pinned toolchain, run `python -I -S -B check_build.py path/to/formal` from this directory. If `obj` and `receipts` are kept in a separate build tree, add its root as a second positional argument. The checker reads the sources and the corresponding objects, verifies the source and object digests, reconstructs the import keys, checks the recorded axiom reports and outputs a JSON record. Build times and timestamps are machine-specific. The archived record describes the build that supplied this proof note. This checker audits the receipts and does not replace the Lean compilation or the independent mathematical review.

## Correspondencia en español

En grafos simples finitos sin triángulos con pesos reales no negativos de suma uno, `finite_window` demuestra la ventana completa para i ≤ 3/100 + 2·10⁻¹⁴. La cota es β ≤ 1/50 − min(2·10⁻¹⁴, d₁/6000). La distancia d₁ cuenta pares ordenados y admite acoplamientos fraccionarios. `finite_equality` caracteriza la igualdad por el modelo de Petersen equilibrado sobre el soporte positivo. `finite_lambda` demuestra la desigualdad simultánea para todo λ entre 0 y 1/4, tanto si se cumplen las dos condiciones escalares sobre i y β como si se supone únicamente d₁ ≤ 10⁻⁸. Se admite igualdad en cada extremo.

La prueba recupera las diez clases desde las hipótesis, comprueba los precios de las sesenta mitades sobre las 300 configuraciones de soporte y devuelve exactamente masa 1/2. En la corrección final se permite un error cuadrático algo mayor que en el texto, 9R²/8 + 11RD. La aritmética exacta conserva las mismas constantes finales. Las tres declaraciones se apoyan exclusivamente en los fundamentos habituales de Lean. La extensión medible a grafones queda en la demostración escrita. El archivo `build.json` y el comprobador `check_build.py` vinculan las firmas, fuentes, objetos, importaciones y salidas literales de axiomas.

