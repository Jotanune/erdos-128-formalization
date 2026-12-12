# The quantitative window in the bipartisation profile

12 December 2026. Comparison of the revised English and Spanish manuscripts with the written proof, Lean statements and independent internal source review. The reviewer of the initial mathematical manuscript subsequently contributed the finite proofs in Lean. The independent assessment of those proofs is the separate formal report. This comparison checks the correspondence of the papers and those reports. No external peer review is implied.

## Changes in scope

The initial mathematical report and the earlier comparison of the two editions describe an earlier state of the formal verification. The finite quantitative window has now been proved. References in those reports to a remaining written-only proof of that window apply to the earlier files only. The statements for general measurable kernels still rely on the written proofs. Nothing in the change to the finite proof establishes a new bound outside the stated interval or for a different distance.

The three declarations in `L128.PetersenStability` use a finite simple triangle-free graph and nonnegative real weights summing to one. In `finite_window`, the upper limit on the minimum deletion cost is 3/100 + η with η = 2/10¹⁴. The half bound is 1/50 − min(η,d₁/6000). In `finite_equality`, the conclusion is equivalent to ten positive-mass classes with common mass 1/10 and disjointness adjacency between their labels at all positive sites. In `finite_lambda`, the domain is the union of the two scalar conditions taken together and the single metric condition d₁ ≤ 1/10⁸. The result holds for every λ in the closed interval [0,1/4]. No d₁ hypothesis is needed to deduce `finite_window`. Neither scalar condition is required for the purely metric alternative.

## Numerical correspondence

The cost of a physical half and that of a cut count each edge once. The edit distance instead uses ordered pairs from two independent draws of an arbitrary coupling. In particular the unfilled mass plus 25 times the *ordered* missing mass is at most (17000000 + 25·160000)η = 21/50000000, below the required 1/2000000. In the purely metric alternative one chooses a coupling within twice the displayed metric threshold, using the infimum property. This asymmetry of normalization matters at both entrances to the local proof.

For the two endpoint prices Lean tests the sixty-mask distribution and all 300 support and side combinations by kernel reduction. The bound for correction of the selected mass is slightly more conservative than in the article. Set R₀ = 203/2000000. The allowance 9R²/8 + 11RD in the finite proof leaves both margins positive even at R₀. In exact arithmetic,

~~~text
3/10000 − 9R₀/8 − 1/6000 = 919/48000000
1/12 − 3/200 − 11R₀ − 1/15 = 3301/6000000.
~~~

This proves the same net gain R/6000 + D/15 as in the manuscript. Since d₁ ≤ R+2D, it gives at least d₁/6000. At equality the two errors must both vanish. A star cut then has cost at most 3/100, so the existing endpoint classification applies even when the initial cut assumption allowed the extra η. No halving of d₁ or truncation of the range of λ is needed.

## Signatures and reproduction

The complete local closure for the window has 158 modules. The original implementation and the independent source review agree on 158 dependency keys, 87 stability source hashes and 249 literal axiom outputs from the stability modules. This count includes auxiliary facts and technical calculations. The three public conclusions use only the standard foundations of Lean 4.21.0.

~~~text
'L128.PetersenStability.finite_lambda' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.PetersenStability.finite_window' depends on axioms: [propext, Classical.choice, Quot.sound]
'L128.PetersenStability.finite_equality' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

I repeated the independent finite calculation from `verify_profile_stability.py`. Reconstructing the sets without using the star parametrization of the Lean proof gives the same sixty hands and the same two endpoint laws. All 300 mask-family tests pass, including the 150 ordinary neighbourhood cases. The exact minimum surplus in the edge inequality is 1/12. The two rational remainders printed above agree with the program output. The checks at masked coordinates use the affine minorant on the whole active cube. The 300 cases are a finite part of the proof and do not stand in for the proof starting from G and w.

## Editorial comparison

The two revised versions explicitly state that the formal proof concerns finite simple triangle-free graphs. All changes to the manuscripts since the preceding reviewed versions are in Section 11, on the scope of formal verification. The increased formal coverage does not change any earlier mathematical display. I checked the sole author, the commented personal declaration, the typesetting records, the archive members, the link from Theorem 1.3 to the three final declarations and the status split for general kernels. The older PDF digests are retained in the previous review. The current edition is identified in `papers.json`.

The English PDF has 17 pages and the Spanish PDF 18. Both have 11 sections, 29 matching labels, six bibliography entries and the same 77 displayed blocks after translation of table headers. All pages were rendered for margin checks at 105 dpi. The updated paragraphs appear on English page 16 and Spanish page 17, without clipping. The two archives contain the matching source and bibliography output, and the typesetting receipts give a clean rebuild byte match for both languages.

| Edition | PDF SHA-256 |
|---|---|
| English | `aa2c1cea581f9a544ccee96d44080a45dcc24d3a139ebe23bcf50507b9ddcc45` |
| Spanish | `d1a66f7ca73eda064f143b3bc45065d7f50f6c6b5580536fe4230753044bd6ba` |

**Verdict.** Favourable for the revised statements of formal coverage. The separate independent review of the finite window is identified by the digest of `PETERSEN_STABILITY.md` in `papers.json`.

## Comprobación de las dos ediciones

Esta revisión sustituye la información anterior sobre el alcance formal de la ventana cuantitativa. Los dos informes previos se conservan para que pueda identificarse la versión a la que se referían. La comprobación de las firmas se ha contrastado con el informe formal independiente. Es una evaluación interna y no constituye arbitraje externo.

La ventana completa está demostrada en Lean para grafos simples finitos sin triángulos, con pesos reales no negativos de suma uno. La ausencia de peso en un vértice no impone ninguna adyacencia al caracterizar la igualdad. La condición puramente métrica basta por sí sola para la desigualdad paramétrica. En la otra vía se necesitan simultáneamente las dos condiciones escalares. Para la cota sin parámetro basta la condición sobre el corte.

El coste de edición utiliza pares ordenados. Por eso el coste de los enlaces ausentes entre tipos aparece multiplicado por dos al pasar de D a d₁. La estimación cuadrática más holgada del código conserva los márgenes positivos indicados arriba y, con ellos, las constantes finales del artículo. La parte para núcleos medibles generales permanece en la demostración escrita. Las tres firmas finales usan únicamente `propext`, `Classical.choice` y `Quot.sound`.

