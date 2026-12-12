# Signed coefficients and the two host catalogues

Internal arithmetic review, 12 December 2026. A second implementation checked the portable certificates against the literal source inputs of the Lean proof. The reviewer also worked on some of the physical inequalities. This note verifies the arithmetic connection independently of the production readers. Separate reviews cover the derivation of the inequalities and the assembly of the final theorem. None of these reviews constitutes external peer review.

**Verdict.** Every packed coefficient, multiplier, signed ceiling, batch total and final coordinate matched. Both host catalogues were complete, without duplicates. The three-column partition test gave the same 107 strictly negative scores when recalculated from the article's square table and from the two formal integer columns. No floating-point feasibility test enters either comparison.

## Reproduction

Use an unmodified source tree and both parts of the certificate release. Replace the three upper-case arguments by paths. `FORMAL_SRC` contains `Bound23`, `Balance`, `HostData` and `data`. `CERTIFICATE_DIRECTORY` contains the certificate ZIP and `supplement`. `FIXED_MASS_DIR` contains both `en/anc` and `es/anc`. Python 3.11 or later with the standard library suffices. Use assertions. Each command runs in one process and writes JSON to standard output. The archived results are `lanes.json` and `seven.json`. Object order and the hashes in these records provide portable comparisons even on systems that translate terminal line endings.

~~~sh
python -I -S -B lanes.py FORMAL_SRC CERTIFICATE_DIRECTORY
python -I -S -B seven.py FORMAL_SRC FIXED_MASS_DIR
~~~

The certificate ZIP has SHA-256 `da1a87343366cb4d408a7a4573dd40cf4346132ce63f4768db75cff23d51a259`. The metadata for the dense primitive vectors have SHA-256 `3618f24f78baa46782d9b05be0dd1de6135673f542f3663515614074120d4a15`. The script reads particular ZIP members in memory and executes no code from the archive.

## Sampling and signs

I generated triangle-free graphs from the one-vertex graph by adjoining a point whose neighbours form an independent set. Deleting the last point proves exhaustiveness. To compare isomorphism classes I ordered vertices by degree and sorted neighbour degrees, grouped vertices with identical open neighbourhoods and minimised the adjacency description over the remaining permutations. False twins may be kept together in a canonical order since every isomorphism preserves their classes. The numbers at orders one through eight were 1, 2, 3, 7, 14, 38, 107 and 410. I decoded the 72-bit host records, checked the padding, the graph axioms and the exact order of the eight-point table in the archive. I checked all 3,280 single deletions and 11,480 two-point deletions. The distinction between the tables matters. The 107 hosts certify a partition inequality, while the six density programs use 410 hosts. Their coordinates are never equated by position.

As a check on repeated samples I took the five-cycle with weights `(0,1,2,1,3)/7`, of ordered density `2/7`. Direct iid enumeration at orders six, seven and eight agreed with deletion and with the marked edge and disjoint edge-pair counts. In particular no injection assumption is possible at these orders. The graph-to-host argument in general uses exchangeability of independent samples, including collisions, and the absence of loops. The example is an arithmetic diagnostic.

For the partition comparison I evaluated every ordered root and both ordered extensions by actual vector inner products. For the other five prices I used an independent summation. The first is `5!` times the number of degree-five points minus `12·5!` times the number of degree-six points. For the second, after fixing the first two points and the degree-test point, the four remaining points must be common neighbours. For the last three, after activation, the constant term over the 24 orders of the free positions is `−2b(b−1)` for `b` residual points. For an unordered edge with two residual ends the quadratic term has factor eight. For one residual end the mixed term has factor twelve for each order of the two unused points. The assignment on the last branch gives precedence to the neighbourhood of the first point, then the third, then the second. These counts reproduce the integer columns `G` and `C` of the Lean data at every host. The sign of

\[
 \frac G{36\cdot10^{14}}+\frac C{6\cdot10^6\cdot7!}
\]

was always negative. The largest value was `−174998209249931/175000000000000` at index 5, numbering from zero. The 107 disjoint permutation orbits contain 133,501 labelled graphs. As an adverse control, halving the second summand makes 60 of the strict tests fail.

## Six closed intervals

For each program let `a` be the coefficient of ordered density and let `s` be the minimum of `aρ` on the active interval. The support of the Bernstein expansion contains that interval. I decoded the six slab records and checked their endpoints and containment. The table gives the minimum of `10³⁰s−U` over every node and host, where `U` is the sum of integer ceilings. All these differences are positive.

| Program | Closed active interval | `a` | Rows | Minimum integer difference |
|---|---|---:|---:|---:|
| A | [23/125, 2617/10000] | −1 | 3,689 | 5068812992203249755495335 |
| B | [2617/10000, 59/200] | 0 | 3,531 | 49369467845148332737073 |
| C | [59/200, 157107/500000] | 0 | 340 | 271726434755294356785217490 |
| D | [157107/500000, 15763/50000] | 1 | 2,069 | 920742420988389918447604 |
| E | [15763/50000, 3197/10000] | 1 | 1,745 | 2261292016828215609641290 |
| F | [3197/10000, 1/2] | 0 | 1,634 | 8318074213990244907076596973 |

Every density of a putative counterexample lies in this union. Taking half the weight at every vertex gives energy `ρ/8`. Weighted Mantel gives `ρ ≤ 1/2`. With support `[l,h]` use `t=(ρ−l)/(h−l)`. Either `(1−t,t)` or `((1−t)²,2t(1−t),t²)` has nonnegative entries of sum one, including endpoints. Averaging the strict inequalities against these coefficients and the host distribution gives a strict upper bound `aρ`. This is the numerical half of the contradiction with the physical lower bound.

For each of 13,008 signed terms in 133 batches, I unpacked each 416-bit cell into a biased input and output and checked every sign and magnitude against the exact reduced primitive and multiplier. For signed numerator `N`, positive denominator `d`, primitive entry `v`, the check was `(q−1)d < 10³⁰Nv ≤ qd`, with `q` also computed by signed floor division. This required 13,626,760 tests, including 6,142,244 zeros. Of 7,409,978 nonintegral values, 3,679,237 were negative. I checked the digit bounds, batch sums, order of concatenation, target shifts and the 5,740 final cells. The terms comprise three density objectives, 1,078 support inequalities, 304 signed links, 672 Gram blocks with 23,660 squares and 10,951 other prices. The script reconstructs the guard and link vectors from the root counts and matches the Gram factor hashes and price fees. Full physical evaluation of the squares and the other price vectors is separate from this signed arithmetic check.

**Discrepancy resolved.** The first checker expected the SHA-256 of every compact array to equal the SHA-256 of its file. It stopped at C. That file has a final line feed. In F the array is the member `/regions/0/upper` of a larger record. The final script checks the exact file hash against the Lean comment and the exact array hash against the supplement, with both special cases stated explicitly. No certificate bytes or acceptance inequality changed.

## Dictamen en español

Revisión aritmética interna del 12 de diciembre de 2026. La segunda implementación comprueba los datos sin importar los verificadores de producción. Quien hizo este cotejo participó en varias de las pruebas físicas. Estas pruebas y la composición final tienen sus propias revisiones cruzadas. No se trata de arbitraje científico externo.

El censo por extensiones independientes reprodujo los 107 grafos de siete posiciones y los 410 de ocho posiciones, sin omisiones ni duplicados. Se comprobaron las 3.280 deleciones de una posición y las 11.480 de dos posiciones. El ensayo con el pentágono de pesos `(0,1,2,1,3)/7` recuperó asimismo las tres distribuciones por muestreo con reposición. En el certificado de particiones se recalcularon los productos escalares y las cinco compras a partir de las raíces y de las aristas sin orientar. Las 107 comparaciones dieron signo estricto. El margen mínimo fue `174998209249931/175000000000000`. Dividir indebidamente el segundo sumando por dos haría fallar 60 comparaciones.

En los seis programas de densidad coincidieron los 13.008 términos con sus signos, los 13.626.760 redondeos por exceso, todos los subtotales y las 5.740 coordenadas finales. Los extremos de cada intervalo activo pertenecen al soporte de su desarrollo de Bernstein. Las desigualdades estrictas se conservan al promediar, incluso en los extremos. La tabla anterior expresa los márgenes mínimos en unidades enteras de `10⁻³⁰`. La diferencia inicial entre dos clases de huellas se debía al salto de línea final en C y al contenedor del registro en F. Se verificaron por separado los bytes de los archivos y los enteros de las tablas. No se modificaron los datos de entrada.
