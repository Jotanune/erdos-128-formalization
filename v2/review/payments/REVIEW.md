# Physical inequalities for the universal threshold

Internal mathematical review, 12 December 2026, with AI assistance. This is a separate examination of the definitions, proofs and exact data in the project. It is not peer review. The rows examined here cover six payment theorems under `L128.Bound23`. Different members of the team examined the remaining families and the final assembly.

| Payment | A | B | C | D | E | F | Total |
|---|---:|---:|---:|---:|---:|---:|---:|
| `Price.Direct` | 1672 | 1672 | 0 | 1002 | 1002 | 1056 | 6404 |
| `Operator.Data` | 1170 | 1170 | 0 | 185 | 185 | 210 | 2920 |
| `Ramp.Data` | 0 | 0 | 0 | 242 | 242 | 0 | 484 |
| `Price.Trio` | 0 | 3 | 2 | 2 | 2 | 0 | 9 |
| `Price.Left` | 0 | 0 | 3 | 4 | 0 | 0 | 7 |
| `Cubic.Data` | 0 | 0 | 0 | 320 | 0 | 80 | 400 |
| Total | 2842 | 2845 | 5 | 1755 | 1431 | 1346 | 10224 |

An appearance is a use of one price in one program, possibly after a change of interval or multiplication by an endpoint factor. These counts do not measure separate mathematical results. The 727 remaining appearances divide into the projected and two-branch families. The universal implication also requires the enclosure of the final rounded combinations, non-price terms and a covering argument.

## Physical interpretation

The local theorem `prices` for each family gives `Paid`. Its graph inputs are a triangle-free simple graph, nonnegative real weights summing to one, the absence of an admissible half cheaper than `23/1000`, and membership of the *actual* ordered density in the given support. The last two inputs are the local assumptions of the contradiction argument. In particular a price inequality or an identification of coefficients does not occur among the assumptions. The two stronger families, `Ramp` and `Cubic`, take the auxiliary selection hypothesis `Selection.Partitions`. Its separate proof is in `Balance.Selection`, audited with the paper on fixed mass. In these two families the use is restricted to densities at least `59/200`.

The product law uses independent, ordered positions. Coinciding vertices are retained. The root condition is an indicator on adjacencies, not a division by the probability of a labelled pattern. Thus a repeated root or a zero-weight site does not pose an exceptional denominator. On four roots the last two pairs are independent after fixing the four positions. On six roots only one pair remains. The extra columns of the histogram in that case have no effect on the integrand. The tally over `8!` permutations is a sum. The integer test absorbs that positive factor. An edge bit on a fresh pair has expectation `ρ = 2E(w)`.

I recomputed all `410 × 8! = 16,531,200` labelled orders from the eight-position graphs. Of these, 4,288,512 match one of the selected four-root patterns, giving 941,169 grouped entries. For six roots the counts are 416,804 orders and 39,712 grouped entries. The counts agree with the compressed tables including the orientation of masks and both pair bits.

## Direct and one-sided prices

The physical subweight is formed before the sign of its imbalance is tested. For the unmarked rules I evaluated the five relevant polynomials in a Bernstein basis on their closed pieces, with exact subdivision. The maximum depth used was 16. In marked rules the retained-neighbourhood denominator has a positive base `1−2A` and the auxiliary denominator `K` is positive. The four-root fields are squares or positive block forms. In a block with diagonal parts `X,V` the off-diagonal parts are `J−qqᵀ` and `−J−qqᵀ`. Substitution of two collinear copies cancels `J`. For each of the 116 matrix fields I independently multiplied the rational factors, including both off-diagonal blocks. There are also 235 squares and 298 scalar fields. For 1,017 slots on 410 hosts I reconstructed all 3,335,760 signed statistics from the histograms.

An anchor at a density different from the physical density can have a negative residual. The proof pays the signed residual with one exposure computed from the same subweight. For a three-anchor rule with outer weights `a,c>0`, the middle anchor is `(cL+aR)/(a+c)`. Giving the three Bernstein coefficients factors `2a,a+c,2c` cancels the exposure after evaluation at the physical density. This would fail if different subweights were silently substituted at the endpoints. I checked the field references, retained root and factors at every occurrence. The direct computation used 3,730 rules and 9,132 anchors, giving 6,622,320 exact coefficients. For seven further rows the left anchor alone is valid since the top of the interval does not exceed the anchor. The two source rules have indices 2973 and 3203 and use slots 2 and 237.

The other nine one-sided rows use the weighted Mantel inequality. For the six-root pattern of index 9 one selects masks 3, 20 and 40. The expectation of `1−2e` on two independently eligible vertices equals the eligible mass squared minus four times the eligible edge cost. This is nonnegative, also when the eligible mass vanishes. The signed histogram divided by 12 has just three nonzero entries, at zero-based hosts 40, 106 and 262, with values `1,2,−1`.

## Two-anchor block forms

The two anchors use the same physical fraction `p`, the same imbalance `2∑wp−1` and the same projection `q`. The marked heavy-side bound uses the scalar square for `2b(2a−(1−2m)a²)`, where `m` is the mass retained in the chosen neighbourhood and `b=23/1000`. The unmarked lower tangent and the light-side estimate use their arity-dependent slopes. The stronger domain uses slopes `2/25` and `37/500`. I checked each projected value on every mask. For two distinct block forms the common exposure is enough. If a single block is used, the correction at an anchor `s` has the factor `(s−ξ)(e−s)`. Here `ξ` is the lower anchor on four roots and the midpoint on six. The bit `e` is sampled independently of the block factor on the other positions. This makes its interpolated expectation exactly pay the square's secant defect, even when the projection is zero.

In the 980 ordinary cases, 593 use two block forms and 387 use a correction, with 1,573 matrix products in all. In the 242 stronger cases, 205 use two forms and 37 a correction, giving 447 matrix products. I reconstructed 3,353,800 and 396,880 coefficients respectively. On the lower interval, multiplication by `2t` or `2(1−t)` is nonnegative even at equality. A subsequent restriction to `7/10+3t/10` has integer coefficients `(9,42,49), (0,30,70), (0,0,100)` after clearing the denominator. The upper restriction to `1013t/1235` gives `1235L,222L+1013R`. No polynomial is extrapolated.


## Cubic correction

I checked the cubic formula independently starting from the physical subweight in `Cubic.Physical`. Write `d` for the mean imbalance, `p` for twice the occupied cost, `Y(s)=(s−4b+cd)q²`, and `T` for the heavy-side polynomial. If `d≥0` the heavy-side estimate pays `dT`. If `d≤0` and `s≥ρ` the light-side estimate pays `dY(s)`. Splitting the sum and difference therefore gives

~~~text
q²(p−2b) − d(Y(s)+T)/2 + |d|(Y(s)−T)/2 ≥ 0.
~~~

The last term is at most `(d²‖N‖²+‖U‖²)/4 + a e/2` when `a≥|d|` and `e≥|Y(s)−T−N·U|`. Neither `q` nor `d` must be nonzero. The residual is controlled after summing all six permutations of a triple. I included the six summands with their multiplicities when two or all three indices coincide. The 240 recipes use 220 marked cases. All 190,515 indexed triples passed the increment identity, and all 381,030 endpoint tests passed at full integer precision.

For an interpolation parameter `t`, the bit on the first independent pair has expectation `ρ=(1−t)L+tR`. The payment on the upper anchor therefore includes precisely `t(ρ−R)‖Δ‖²/(4(R−L)) = −t(1−t)‖Δ‖²/4`. This converts the affine interpolation of the squared norms into the squared norm of the interpolated vector. At a density below the lower anchor, the lower-anchor estimate alone applies. It is not necessary to assert that the upper-anchor estimate is separately nonnegative. The host multiplier in the integer representation is `4H⁵`. I checked the full 328,000 reweighted coefficients including all 160 one-sided uses, 160 restrictions in the upper interval and 80 uses in the final interval.

## Integrity and trust

The comparisons cover 10,715,350 signed entries in the public summand stream. A summand can include an all-zero coordinate at an endpoint, for instance after restricting a quadratic to part of its interval. My initial parser assumed that the list of written nodes was exactly the list of nonzero nodes. The first discrepancies were terms 1672 in A and B. Inspection showed that the integer array always has a full block of 410 entries for each *program* node, whereas the node list can name a subset or an expressly zero block. I corrected the parser, kept all zero blocks in the equality tests and checked every signed coefficient. I found no counterexample to the six payments.

The receipt checker follows 912 local Lean modules, 483 of them in the five selected directory trees. For every transitive module I matched the source, imported keys, binary inputs and object hashes and checked the version, thread count and elapsed limit. The compiled checks occur in 410 modules, one in `Even`, 190 in `Price`, 130 in `Operator`, 37 in `Ramp`, two in `Marginal` and 50 in `Cubic`. The five structural families involve no new axiom. Compiled arithmetic adds `Lean.ofReduceBool` to the trust base alongside the three standard axioms. The actual transcripts are in `build.json` under `receipts`. In particular,

~~~
'L128.Bound23.Price.Direct.prices' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'L128.Bound23.Operator.Data.prices' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'L128.Bound23.Ramp.Data.prices' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'L128.Bound23.Price.Trio.prices' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'L128.Bound23.Price.Left.prices' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'L128.Bound23.Cubic.Data.prices' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
~~~

Each corresponding `lengths` statement has only `propext`, `Classical.choice` and `Quot.sound`. Checking these receipts is distinct from a clean rebuild by the distributor.

## Replay

The scripts are independent readers of the packed inputs and the separate certificate export. They do not execute the emitter. Use a standard Python 3 interpreter with assertions enabled, without third-party packages, and set `SRC` to the formal `src` directory and `TERMS` to the directory containing `summands.json` and the six compressed arrays.

~~~sh
for check in histograms statistics23 direct marginal operator23 cubic23
do
  python -I -S -B "$check.py" "$SRC" "$TERMS" > "$check.replay.json" || exit 1
done
python -I -S -B check_build.py "$SRC/.." > build.replay.json
~~~

Compare the parsed JSON objects. For a new clean build the measured times and object hashes can vary. The receipt checker accepts an additional argument for a different object tree.

## Dictamen en español

En esta revisión interna asistida por IA comprobé las seis familias de la tabla a partir de las desigualdades físicas y del contenido numérico suministrado a Lean. La ley de muestreo conserva las coincidencias y el orden de las posiciones. Las caras extremas y las masas nulas no exigen dividir por la masa de una bandera. La densidad cuenta dos orientaciones y el coste de la mitad cuenta cada arista una vez. Los resultados sobre las dos familias con umbral de densidad `59/200` utilizan el enunciado auxiliar de particiones, cuya demostración independiente de esta aplicación figura en `Balance.Selection`.

El segundo recuento cubre las 16.531.200 permutaciones de ocho posiciones, las 3.335.760 coordenadas de las estadísticas directas y las 10.715.350 entradas finales de las 10.224 apariciones examinadas. En las reglas de tres anclas se comprueba la cancelación en la densidad física, sin imponer que cada ancla por separado tenga signo positivo. En la corrección cúbica se respetan las seis permutaciones de cada terna, aun con repeticiones. La verificación de los datos incluyó 2.020 productos de bloques de los dos métodos de interpolación, además de los 116 de los campos directos. El tratamiento inicial de las coordenadas nulas en mi lector falló en los dos primeros ejemplos documentados. Corregí su interpretación y repetí la comparación de todos los enteros, incluidos los bloques nulos.

Los recibos examinados abarcan 912 módulos locales transitivos, de los que 410 emplean evaluación compilada directa. Las firmas de pago tienen las cuatro dependencias indicadas arriba. El dictamen es favorable para estas familias concretas. El ensamblaje de las familias restantes, los términos que no son precios y la deducción universal se examinan por separado. Esta revisión no equivale a evaluación externa.

