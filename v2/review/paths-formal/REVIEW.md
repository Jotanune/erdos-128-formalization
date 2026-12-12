# Finite path and quadrilateral theorems

Internal review with AI assistance, 12 December 2026. This supplements the independent review of the written paper. It supersedes that review's earlier description of partial formal coverage. It is not external peer review.

## Mathematical checks

I compared the statements of `L128.Paths.Plan.finite_path` and `L128.Paths.Plan.finite_band` with both final editions. In `Paths.Space` the kernel is symmetric and takes real values in the unit interval. The weights may vanish. Triangle products must vanish pointwise. Setting every row and column of a null vertex to zero preserves all the averages, so the finite almost-everywhere version follows too. Repeated samples are retained. The lengths are measured in vertices. The labelled induced path densities reduce to `x` and `z−u` because each of the distance-two chords closes a triangle and the last chord closes a quadrilateral. The strict ratio requires `x>0`.

The penalty in the absolute decimal estimate is `2V/25 + J/100`. In the density-sensitive version it is `K V + J/100`, with `K = 3(r−21/100)/2` below `1/4` and the maximum of this expression and `2/25` at and above `1/4`. The parameter obeys `t>0`, `t²+t≥1` and `t≤2`. The factorization in `parameter_unique` has strictly positive second factor on this interval. Both endpoint densities belong to the theorem.

The earlier check of the 28 moment entries used thirteen independent evaluations and rational interpolation. Here I also decoded all eleven Bernstein witnesses in `Short` and `Wide`. Restoring one to each stored unsigned coefficient and clearing the interval scale recovers the 446 positive coefficients from the printed formulas, including the three determinants on each interval. For each polynomial I used its degree plus one interpolation values, checked the remaining values through argument 119 and checked the limiting endpoint. In Lean the identity follows separately from the coefficient bound and divisibility in `Digits.Rep.detect`. The strict inequality for the decimal envelope follows from the positive gap at the rational tangent after subtracting half its squared slope. It does not assert attainability by a graph.

The finite spectral argument sets `g=d−r`. When the variance `V` is positive, write `ξ=−⟨g,Wg⟩/V`. Cauchy–Schwarz gives `⟨g,W²g⟩≥ξ²V`. Expanding the squared norm of the codegree kernel minus its mean minus `(ξ²/V)g⊗g` gives `u≥x²+ξ⁴`. The zero-variance branch uses `ξ=0`. This reproduces the two inequalities needed by the paper without a claim that the finite proof constructs an eigenvector.

At equality, positive definiteness of the residual forces regularity for the path inequality. The absolute cycle equality forces zero variance. Regularity makes the two equality statements equivalent. The weighted dispersion vanishes on the positive support. Whenever the edge intensity is less than one, the codegree is either `r` or `rσ`, both positive. Since the product of the intensity and the codegree vanishes, this excludes strictly intermediate intensities. The first codegree case identifies twins on the positive support. The class masses are all `1/(tB)`. On the quotient, the order, degree and common-neighbour count at distinct nonadjacent pairs are `tB,tA,t(t+1)`. The latter integer lies between one and six. Values 3, 4 and 5 put the degree strictly between consecutive integers. For 1, 2 and 6 the arithmetic leaves exactly the three parameter sets stated in the paper. Conversely the four-cycle density is `r²/n + (μ/n)²(1−r−1/n)`. Neither direction requires a separate classification or uniqueness theorem for the strongly regular graphs.

I reconstructed the pentagon, Clebsch and Higman–Sims examples independently from the stated constructions. Their induced path ratios are `1/10`, `3/20` and `42/275`. The mean edge-based half cost on Clebsch is `27/1024`. I also tested a replicated weighted pentagon with a null site, a fractional kernel, and the zero kernel. The last case shows why one must exclude `x=0` in the strict estimate.

## Formal and editorial receipts

All 43 local modules in the import closure of `Paths.Main` have matching versions, dependency keys, source hashes and object hashes. There was no compiled evaluation in this closure. The literal outputs include

~~~
'L128.Paths.Plan.finite_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.Paths.Plan.finite_band' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

The main key is `ff821c4c2981c7c6a162bc1e4ef4a2c4b35457287b64f48b34c45f1f6a8fd606`. See `build.json` for the type signatures and transcripts. The final English and Spanish PDFs contain 11 and 12 pages and agree on 56 displayed formula groups and tables. I checked the new scope paragraphs, the renderings and the archived inputs. The general graphon argument remains a written proof. I found no material discrepancy in the revised scope. See `paper.json` for the final digests.

Use Python with assertions enabled. The last command requires the earlier independent table reader at the exact digest embedded in the script.

~~~sh
python -I -S -B check_build.py path/to/formal
python -I -S -B equality.py
python -I -S -B witnesses.py path/to/formal/src path/to/paths/check_residual.py
~~~

## Dictamen en español

Revisión interna asistida por IA, favorable para las dos versiones finales. Este añadido sustituye la descripción inicial del alcance formal. Lean demuestra ambos teoremas en todo espacio finito de probabilidad, incluidas las intensidades fraccionarias y los pesos nulos. Se pide que cada producto triangular se anule puntualmente. Si sólo se anula casi por doquier se pueden poner a cero las filas y columnas de los puntos sin masa. Se conservan las repeticiones en el muestreo. La primera desigualdad es estricta para `x>0`. La segunda cubre ambos extremos e incluye los dos criterios de igualdad sobre el soporte. No se presupone la unicidad de los grafos fuertemente regulares.

El contraste adicional abarcó los 446 coeficientes positivos de los once testigos de intervalo, las regularidades y cogrados, el argumento por Bessel con varianza nula o positiva y el recíproco para los tres juegos de parámetros. Reconstruí por separado los tres ejemplos. Los 43 módulos transitivos sólo usan axiomas estándar. El cálculo sobre grafones generales permanece demostrado por escrito. Los 56 bloques de fórmulas y tablas coinciden, y los PDF de 11 y 12 páginas incorporan el alcance formal correcto. Este dictamen no constituye una evaluación externa.

