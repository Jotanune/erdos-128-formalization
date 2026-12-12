# The bipartisation profile, final manuscript check

12 December 2026. Internal review of the revised paper in English and Spanish. The initial reviewer of the written paper later contributed the finite Lean formalisation. An independent internal reader reviewed that formalisation. The present note compares the revised papers with both reviews. It is not a third independent assessment of the code or external peer review.

**Verdict.** Both final texts describe the finite Lean proof correctly. The earlier assessment of the written mathematics continues to apply. Its account of the formal coverage is superseded by the separate formal report and §11 of the revised paper. The references to the two earlier contributions by the same author are distinct. The earlier fixed-budget implication uses the inclusive condition `i ≤ 3/80` and the strict conclusion `β < 23/1000`. Section 3 of the archived main paper contains exactly this implication. The profile now determined concerns budgets in `[0, 3/100]`. The fixed-budget reference does not establish sharpness of the profile.

For the additional orientation argument in §11, the smaller side has mass `2/5`. The total mass of the events `k ≤ 1` in the two opposite orientations is exactly `2/5`. In the larger of these events an independent occupation of mass `1/5` may be taken proportionally. The selected three classes have mass `3/10`, have no internal edges and charge `k/10` per unit. Equality excludes positive mass at `k = 0`. The already determined pairwise moments then give a zero integral for `(k−1)(3−k)`, nonnegative on the three remaining values. Only odd words can occur. This agrees with the identification by disjoint pairs, including the restriction to positive sites.

The finite theorem is a supremum, with exact finite examples at rational parameters. It does not assert attainment by a finite graph at arbitrary irrational parameters. The extensions and strictness, the two implications at the Petersen endpoint and the support qualification agree with the formal statements. The argument for general kernels and the quantitative stability window are written proofs. The sixteen relevant axiom outputs recorded in `papers.json` all use only `propext`, `Classical.choice` and `Quot.sound`. Source and object hashes matched the declaration ledger at review time. The separate formal review covers 71 modules including the 32 for this profile.

Both PDFs have 17 pages, 29 matching labels, six bibliography entries and 77 matching displayed formulas and tables after language-specific headers are removed. A 105 dpi raster check left at least 105 pixels to every page edge. The English bibliography carries its last entry to page 17. No statement is truncated. Each submission archive contains its matching source and bibliography output. The typesetting records report a byte-identical clean archive rebuild in each language.

| Item | SHA-256 |
| --- | --- |
| English PDF | `bb391393c9c59a5f5340f0b6a87f7d565253cfc4d7f225a255c0a1a3069076e7` |
| Spanish PDF | `95b47e43a59518fee932590d1c9ca99f025ed3f3b120dd0896de60cccd72ffed` |
| First manuscript review | `04195e782b1c220bc973609acaa0041da5a44b8171cbd9f9da67550d374eb6c8` |
| Independent formal review | `9ceeb157ed7119a429f1660628f3b67346b1d947dddba3a2d774ebce94a8b7a6` |
| Formal review ledger | `3895dee7e14b2794fcf20aadaac1716b011cd3e78353161d48666d88db504c23` |

## Cotejo de la versión final

12 de diciembre de 2026. Dictamen interno favorable en ambos idiomas. Quien revisó inicialmente el manuscrito participó después en el desarrollo finito en Lean. La comprobación independiente de dicho desarrollo corresponde al segundo informe de la tabla. Este cotejo no implica arbitraje externo.

La nueva cita de la sección 3 del artículo anterior distingue el resultado para un presupuesto fijo de la curva óptima demostrada ahora en `[0, 3/100]`. En el argumento de paridad, las dos orientaciones opuestas reparten la masa `2/5` de la orilla menor entre los sucesos respectivos `k ≤ 1`. En uno de ellos cabe añadir una masa `1/5` proporcionalmente. La igualdad en el coste excluye `k = 0` en masa positiva. Como `(k−1)(3−k)` es entonces no negativo y tiene integral nula, queda excluido también `k = 2`.

El alcance formal descrito en la sección 11 reemplaza la información provisional del primer informe. Comprende el supremo finito, los ejemplos racionales, la extensión y el reconocimiento del Petersen equilibrado sobre el soporte. Las pruebas sobre núcleos generales y la estimación cuantitativa de estabilidad siguen siendo argumentos escritos. Los dieciséis registros de axiomas pertinentes usan únicamente los fundamentos estándar de Lean. Las páginas, las fórmulas, las etiquetas y los dos paquetes coinciden con los datos de `papers.json`. No se detectaron omisiones al revisar las páginas finales.
