# Three-colour theorem and the common threshold in Lean

Independent internal review with AI assistance, 12 December 2026. This is a second check within the project, without external peer review. This addendum concerns the formal proof for the ordered threshold `4859/20000`. The original paper review concerned the written proof with two separate certificates. The older certificate for `607/2500` is unnecessary in the formal proof.

## Physical interpretation

The finite model has nonnegative capacities of total mass one, symmetric intensities in the unit interval and a properly three-coloured triangle-free support. In `Colours.Intensity` the form `J(A,f,f)` counts each edge twice. `E(A,f)` divides by two. The density hypothesis therefore reads `2 E(A,w) ≤ 4859/20000`, or `40000 |E| ≤ 4859 n²` on an unweighted simple graph. The typed claim for intensities includes the implication that any two consecutive positive entries force the closing entry to vanish. The proper-colouring condition excludes nonzero diagonal entries. The discrete conclusion uses `⌊n/2⌋`, with a strictly smaller cost than `n²/50`, and requires positive order.

I checked the following steps against the physical definitions. The compact minimum exists on the nonempty box slice. Scaling by `1/(50b)` when `b ≥ 1/50` stays in the admissible intensity range. The independent-set estimate first raises all allowed entries to one and uses an actual physical completion in the support. Monotonicity then returns to the original cost. This step applies even to the neighbourhood of a zero-mass vertex. The colour sizes follow from the three individual upper bounds and the pair receipts. The exchange step uses the slack on both sides, including the third colour, before centering its selector. An arbitrary constant shift in the selector disappears because the weighted mean of the variation is zero.

In the threshold argument I checked both cases of `1/2−mass P ≤ mass U`. At exact fill the product in the additional slope test vanishes. If capacity is short, the increment of `E(x)+q(E(w)−J(x,w))` is at most `(1−q)M` per unit. Taking the threshold `M` is therefore legitimate. For sufficient capacity the same threshold is chosen once by the weighted quantile, including its whole tied level, before testing all selectors. The slope controls the quadratic cost by `2 E(f) ≤ J(f,U)` for `0 ≤ f ≤ U`. No new quantile is selected after conditioning on a row.

The sampling law in `Coins`, `Sample` and `Symmetry` draws six sites independently with replacement. Each unordered pair of positions uses a distinct address `(max i j,min i j)`. Permuting sites permutes these addresses and fixes the unused part of the array. Thus repeated vertices do not cause repeated coins. The proof of positivity of the Gram products conditions on all sites and randomness of the prefix. For the reserve product the two independent wings occupy positions 2 and 3. The quantile uses 4 and 5, plus the same fixed prefix. A matrix entry can have either sign. Only its conditional expectation is used. For the selector depending on the candidate's price, the two real roots at positions 1 and 2 are held fixed and the candidate at 0 is integrated over its entire law. Interpolation of the two integer endpoints therefore preserves the admissible range.

## Certifying the actual packing and the common maximum

The independent routine `second_pass.py` checks the adjacency and cost arithmetic using the earlier independent enumerator. It checks the public witness against the bytes read by the Lean elaborators. All 66 signed matrix blocks agree, including 25,047 padded entries, 25,047 padded factor coefficients and all code remappings. A missing code maps to a zero column. All 1,189 scalar and selector rows agree, including the 30 signed-mask shifts, even after imposing the clipping rule.

For each labelled view the reader separately calculates its six-position contribution and both endpoints of its five-position prefix. It multiplies their sum by `4320 × 20000` and adds `10²⁴ (4859−20000 A₀₁)`. The density debit uses a single ordered pair. Summing over the `6! × 3!` orders and names then divides out exactly on comparing with the article. The six maxima are taken after adding all permutations with the same first position, including all possible deletions. Even repeated sites may be maximized separately for an upper bound. This joint computation improves 292 of the 307 residuals compared with separate deletion maxima. The minimum agrees in both versions, `75923191985862962907/312500000000000000000`. The largest signed test is `−364120251391984527360000000`. In particular every test is strictly negative.

`orbits.py` also checks that the 38 underlying hosts and the 729 colour assignments per host yield 5,499 admissible views, that all supplied permutations and inverse permutations are correct and that the 307 published representatives and 307 packed representatives correspond bijectively up to the two actions. The original independent enumeration directly covers all 622,995 valid labelled views.

To reproduce the numerical review in this directory, the first argument is the article's ancillary directory, the second is the formal source tree and the third is the independent written-proof reader with its sibling `residuals.json`. The reader's SHA-256 is fixed before importing it.

~~~sh
python -I -S -B second_pass.py path/to/anc path/to/formal/src path/to/three/verify_independent.py > readout.json
python -I -S -B orbits.py path/to/formal/src > orbits.json
~~~

Compare the parsed JSON objects against the archived results. Python assertions must be enabled.

## Dictamen en español

Revisión interna asistida por IA, 12 de diciembre de 2026. La hipótesis de densidad usa aristas orientadas y el coste de la mitad se divide por dos. En un grafo simple de orden positivo el umbral equivale a `40000 |E| ≤ 4859 n²`. El argumento ponderado permite capacidades nulas e intensidades simétricas en el intervalo unidad. He comprobado la compra física, la existencia de un umbral común antes de probar los selectores y la validez de la rama de reserva insuficiente. La ley de muestreo asigna una moneda a cada par de posiciones. Incluso si se repiten vértices, las dos extensiones son independientes al fijar los datos completos del prefijo. La reserva usa dos observaciones adicionales distintas de las extensiones del bloque cuadrático.

Verifiqué por separado los 66 bloques y las 1.189 filas remapeadas, así como las 5.499 coloraciones admisibles de los 38 representantes sin colores. Contrasté el entero terminal sobre 622.995 vistas etiquetadas y las 307 órbitas. Al agrupar los máximos por posición inicial común a las seis posibles supresiones, la estimación mejora en 292 órbitas y conserva el mínimo exacto del artículo. La prueba formal utiliza sólo el certificado de `4859/20000`. Esta segunda revisión no constituye evaluación externa.

## Closing revision and proof receipts

The last section in both languages correctly distinguishes taking a common maximum in Lean from taking six separate maxima in the ancillary calculation. It also distinguishes the simple support graph from the intensity matrix. I compared the statements of `weighted`, `intensities`, `physical`, `simple` and `ordinary` with the hypotheses of the article. None requires table validity, a price identity or a prior sparse half as a premise.

Running `python -I -S -B check_build.py path/to/formal` on the proof build verified the Lean version, thread count, direct file inputs, dependency keys and source and object digests in all 170 local transitive module receipts. The 98 modules under `Colours` include 54 uses of compiled evaluation, in `Factor`, `Reorder` and 52 batches of signs, six at once except the final one. I found no custom axiom or incomplete proof marker in the closure. The literal main outputs are in `build.json` under `receipts / Colours.Main / output`. For example,

~~~
'L128.Colours.intensities' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'L128.Colours.ordinary' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
~~~

The three standard axioms are distinct from the reliance on compiled evaluation. The independent enumeration provides a separate arithmetic check of the latter. The module key of `Colours.Main` is `ad302e76aa509f5f601ef36bc8befde3f92980ce77a52f668f585c9b89d17ad6`.

En ambos idiomas, el último apartado identifica correctamente las hipótesis, el factor de escala y el certificado usado en Lean. Las cinco firmas principales se corresponden con los enunciados matemáticos. Se contrastaron las claves, fuentes, objetos, entradas y dependencias de los 170 módulos del cierre local. De los 98 propios de colores, 54 emplean evaluación compilada. Se trata de la factorización, la reducción de órbitas y los 52 lotes de signos. No se presupone la validez de estas tablas. La revisión de los recibos de compilación complementa el segundo recuento entero y no constituye una repetición independiente del compilador.


The final English and Spanish PDFs contain 10 and 11 pages. The 40 displayed formula groups and tables agree after the table headers are translated. I checked the new paragraph, the numbered cross-references, the archived sources against the typesetter's receipts and the rendered page layouts. The final hashes appear in `paper.json`. I found no remaining discrepancy that changes the theorem or its scope.

Los PDF finales constan de 10 y 11 páginas. Concuerdan los 40 bloques de fórmulas y tablas tras traducir las cabeceras. He revisado la correspondencia final con Lean, la numeración, las fuentes empaquetadas y la composición de las páginas. El dictamen interno sobre estas versiones es favorable.

