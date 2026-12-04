# Erdős 128 · Investigación híbrida con Eriksson

<!-- world_best -->
**Mejor cota universal demostrada, β < 477/20000 = 0,02385.** Los 33 programas cubren 32 intervalos físicos de densidad, 1 por dos ramas. Hay 13530 precios racionales cotejados. La formalización Lean del trayecto completo sigue abierta. [Prueba](ENTREGA_489/RESULTADO_MUNDIAL_477d20000.md) · [Certificados](ENTREGA_489/cases_477d20000/FREEZE.json)
<!-- endworld_best -->

| Umbral | Evidencia |
|---|---|
| \(0,024773\) | Primera mejora del método de Eriksson mediante descuento bipartito |
| \(49/2000-2^{-40}\) | Corolario compilado del intervalo del bosque histórico |
| \(0,02445\) | 16 → 0 orígenes y 3.208 → 0 hojas pendientes en sus dominios físicos |
| \(0,02444995\) y \(0,024445\) | Dos transferencias exactas de las guardas y del funcional |
| \(0,0244\) | Certificado único a partir de las dos colas de densidad y el teorema del corte barato |
| \(0,0243\) | Dos pruebas con todos los coeficientes estrictamente negativos |
| 0,0242 y 0,0241 | Dos y siete intervalos con recuento doble |
| 0,024 | Once intervalos y 4.510 precios con recuento doble |
| 0,023999999 | Descuento universal certificado |
| 0,02397 | Corte barato con raíz escogida por grado y once certificados de densidad |
| 0,02395 y 0,023925 | Dos pruebas con 21 intervalos de densidad cada una |
| 0,0239 | 22 intervalos cubren todas las densidades, con 9.020 precios comprobados |
| 0,023875 | 24 intervalos y 9.840 precios racionales coincidentes |
| 0,02385 | 32 intervalos, 33 programas y 13530 precios |
| 0,0238 y 0,02375 | Exploración por intervalos de densidad |
| \(1/50\) | Conjetura abierta |

El cierre de 489/20000 usa las reducciones B03–B09. La prueba posterior de 243/10000 alcanza el intervalo central directamente a partir del teorema del corte barato y del resultado publicado de Balogh, Clemen y Lidický. [Entrega de 489/20000](ENTREGA_489/RESULTADO.md) · [Cobertura por origen](ENTREGA_489/COVERAGE_489.json) · [Cota 0,024445](ENTREGA_489/024445/FREEZE.json) · [Cota 0,0244](ENTREGA_489/c3w/c3w_receipt.json)

**Estado formal.** Lean 4.21 comprueba el paso desde los resultados ordinarios de corte hasta la banda de densidad, las compras físicas marcadas y los signos de tablas concretas. El recuento de banderas se comprueba por programas racionales independientes. Sigue pendiente un único teorema Lean desde el grafo original hasta la última cota. [Reducción desde el teorema publicado](margin/closure489/PrintedBCL.lean) · [Corte sobre seis raíces](c2_physical/HCPhys.lean) · [Dos compras sobre un corte](c2_physical/next/TwoArms.lean) · [Obligaciones](OPEN_OBLIGATIONS.md)

[Resultados certificados](CERTIFIED_RESULTS.md) · [Ablaciones](ABLATION.md) · [Registro](RESEARCH_LOG.md) · [Procedencia](NOVELTY_AUDIT.md) · [Barreras comprobadas](NO_GO.md)

