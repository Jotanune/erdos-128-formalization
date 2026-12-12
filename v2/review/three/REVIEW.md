# Sparse halves in three-colourable triangle-free graphs

Internal AI-assisted mathematical and editorial review, 12 December 2026. A second implementation checked the complete finite calculation. No external peer review is implied. See `paper.json` for the precise source and publication digests.

**Verdict.** The proof is convincing within the stated range. The support graph must be triangle-free and properly coloured with at most three colours. Vertex masses are nonnegative and edge intensities lie in the closed unit interval. The conclusion at the prescribed density is strict. The proof does not cover the entire class without a density bound. The principal assertion remains a written computer-assisted proof.

## Issue found and corrected

The first manuscript reviewed cited the public claims of [0.12065](https://github.com/lefttosolve2/open-math-agents/pull/244605#issuecomment-7578592629) and [0.1211](https://github.com/lefttosolve2/open-math-agents/pull/244605#issuecomment-7578711192) by faddat. It omitted a [later post in that discussion](https://github.com/lefttosolve2/open-math-agents/pull/244605#issuecomment-7579604221) announcing a non-strict conclusion up to `243/2000=0.1215` for even orders. I checked the [associated manuscript](https://gist.github.com/faddat/b6d52d60c5b43c7f162ee84dfc41c76b/9bb5cfcac60710fab3800551719076fd3c8be0f9). The biregular hypothesis belongs to a different assertion. I did not validate the other author's complete computation.

Both versions now explicitly contrast the new strict conclusion with the slightly higher threshold of that announcement. I checked the transfer argument in the revision. The union bound over `2^N` subsets is harmless because the exponent in Hoeffding's inequality grows as `N^(3/2)`. Projection of the selected half into its fibres and passage to the limit work in the closed simplex. Dilution then treats equality at the density cap. Consequently the non-strict weighted conclusion would already follow from the announcement. The paper offers an independent method and does not rely on a claim to priority.

## Reconstruction from the physical model

I used unordered cost throughout. The density of the sample is twice this quantity. Pairwise transfer is concave, so dropping the last fractional site for odd order preserves the strict upper bound. Rescaling positive intensities by `1/(50b)` is legitimate precisely because `b≥1/50`. Raising positive entries to one for the [independence estimate](https://arxiv.org/pdf/2104.09406v2) cannot reduce the optimum. This bounds every colour mass by `2/5` and hence below by `1/5`.

I recomputed the ordered-pair exchange, both signs of the centred selector and the lower bound on both available exchange fractions. In the neighbourhood quantile, the short reserve uses the bounded one-sided derivative of the complementary cost, with `T=M`. At exact fill the product in the slope row vanishes. The common price is chosen before a selector, including the selector depending on the candidate's price. In the latter test it is important to average the fixed term over all candidates.

For a random sample, independent coins are attached to pairs of **positions**. Conditioning only on the prefix code could correlate the two flags. Conditioning on the actual prefix sites, the prefix bits and the colour permutation, as in the manuscript, gives identical independent flag extensions even on repeated sites. In the quantile multiplier the two flags use positions 2 and 3. The remaining observation uses 4 and 5. Thus the product of conditional means is legitimate with a common centre. The scalings in the size, pair, slope and quantile rows are respectively 9, 50, 20 and 100.

## Independent finite calculation

I ran the supplied reader and wrote `verify_independent.py` separately. It reads no project code. For each colouring it enumerates all subsets of the cross-colour pairs and filters triangles. It then verifies disjoint orbits and exhaustion, including all 622,995 labelled graphs of order six. At order five it tries all 32 simultaneous endpoint substitutions for the five prices. The order-six summation includes all 4,320 permutations with multiplicities. All 614 terminal fractions agree with the first reader, including the six deletions at each word. The original representatives only choose the order of the independent orbit checks. A missing, repeated or illegal orbit causes rejection.

The second certificate has minimum `75923191985862962907/312500000000000000000`. The gap over the ordered threshold `4859/20000` is exactly `1316985862962907/312500000000000000000`. The upper guard `2433/10000` is larger than the threshold. This direction matters when using the contradiction argument. The finite arithmetic does not check the validity of the physical inequalities in Lean.

To repeat the two checks from this directory, replace `path/to/anc` by the article's ancillary directory.

~~~sh
python -I -S -B path/to/anc/check_three.py > first.json
python -I -S -B verify_independent.py path/to/anc > second.json
~~~

Compare the parsed JSON objects against `residuals.json` and `independent.json`. The second program reads the saved list `residuals.json` beside itself. Assertions must be enabled.

---

## Dictamen en español

**Favorable tras corregir una omisión bibliográfica.** Revisión interna del 12 de diciembre de 2026, asistida por IA, sin evaluación externa. La versión inicial citaba dos umbrales de faddat, pero faltaba el posterior anuncio de 0,1215. Comprobé que en este último la birregularidad sólo se exige para otro enunciado. El valor aquí obtenido, 0,121475 en unidades de aristas sobre el cuadrado del orden, es algo menor. La revisión distingue el carácter estricto de la conclusión y la independencia del método. La afirmación no estricta con pesos e intensidades se deduciría también del anuncio por desdoblamiento, concentración simultánea, proyección y paso al límite.

Rehice las desigualdades de intercambio y el argumento del cuantil, incluido el caso de reserva insuficiente. La misma tarifa debe fijarse antes de elegir el selector. La independencia condicional de las extensiones se justifica fijando los vértices reales del prefijo, sus bits y la permutación de colores. Las monedas corresponden a pares de posiciones. Esto permite coincidencias sin alterar los factores ni las esperanzas. Comprobé por separado los cuatro factores de normalización y el sentido de la cota superior de densidad.

Mi segundo lector enumera todos los subconjuntos de aristas compatibles con cada coloración, filtra los triángulos y comprueba la partición de las 622.995 configuraciones etiquetadas en 307 órbitas. A orden cinco prueba las 32 asignaciones extremas simultáneas. A orden seis incluye las 4.320 permutaciones con sus multiplicidades. Las 614 fracciones terminales coinciden con las del primer lector, con margen estricto. La comprobación de las dos versiones incluye las cuarenta expresiones destacadas y tablas, los créditos y las hipótesis. La prueba es un argumento matemático con cálculo exacto asistido por ordenador. El teorema general de tres colores no se presenta como formalizado en Lean.

