# Resultados comprobados

<!-- world_best -->
**Mejor cota universal demostrada, β < 477/20000 = 0,02385.** Los 33 programas cubren 32 intervalos físicos de densidad, 1 por dos ramas. Hay 13530 precios racionales cotejados. La formalización Lean del trayecto completo sigue abierta. [Prueba](ENTREGA_489/RESULTADO_MUNDIAL_477d20000.md) · [Certificados](ENTREGA_489/cases_477d20000/FREEZE.json)
<!-- endworld_best -->

<!-- two_case -->
A 477/20000 quedó excluido todo el intervalo [5683/20000,1847/6400]. La probabilidad z de observar 2K₂, una arista con dos posiciones aisladas o P₄ se compara con 2048/4823. En cada rama, cuatro muestras nuevas producen una desigualdad física distinta. El recuento independiente confirmó 820 precios negativos. [Argumento y dominio](c2_marked/SCALAR_BRANCH.md) · [Duales](c4_master/branch4/p9west2385_5683d20000_1847d6400_replay.json)
<!-- endtwo_case -->



<!-- independent_budget -->
A 239/10000 se usó un contraste de cuatro vértices cuyo valor físico queda entre 16907/1250 y 140059/10000 bajo las hipótesis exactas de la última banda. Dos certificados auxiliares de 410 columnas prueban los extremos. La ley de dos muestras disjuntas transforma ese intervalo en una fila del certificado principal. [Dos certificados y hashes](c4_master/anchors/2bdebaa4573ae228d2d1ee9a347196926789d118b5fbc3835f8f8cc8155ea27d.json) · [Identidad formal](c2_marked/BootstrapFour.lean)
<!-- endindependent_budget -->



## Exclusión universal estricta y segundo umbral

**Primer descenso después de 489/20000: β < 488999/20000000 = 0,02444995.** Un mismo funcional contradice en los 410 tipos toda ley de la región residual. Las reducciones físicas auditadas cubren su complemento para el mismo grafo y los mismos pesos. Las 3.208 hojas de los 16 orígenes están cubiertas en su parte física. La demostración física y la aritmética exacta cierran los dos umbrales. Lean 4.21 verifica componentes y signos. Sigue pendiente el enlace completo en Lean desde las definiciones de grafos hasta el resultado universal. [Demostración de 489/20000](ENTREGA_489/RESULTADO.md) · [Cobertura por origen](ENTREGA_489/COVERAGE_489.json) · [Certificado de 0,02444995](ENTREGA_489/02444995/FREEZE.json)

A 489/20000 el máximo del funcional es −3,99781075184·10⁻⁶. A 488999/20000000 es −3,92304918333·10⁻⁶. En ambos casos los 410 signos son estrictos; el margen es el del funcional de banderas con los multiplicadores congelados. Las 402 filas reciben las hipótesis de las cinco guardas históricas y los insumos ordinarios de corte. El número del margen no mide directamente la distancia en β.

## Extremo universal del bosque archivado

Para todo grafo simple finito libre de triángulos y todo peso en su símplex, $\beta<49/2000-2^{-40}=3367254359939/137438953472000$. El nuevo corolario especializa el intervalo cerrado ya documentado en el manuscrito de la suite. Conserva las tres entradas publicadas de corte de Balogh, Clemen y Lidický. Lean 4.21 verificó el extremo. El replay reconstruyó 189 y 98.886 hojas, las 19 máscaras y 831 pares de hashes fuente/objeto. [Demostración Lean](margin/BandEndpoint.lean) · [Recibo congelado](margin/ENDPOINT_FREEZE.json) · [Reconstrucción independiente](margin/endpoint_replay.json)

La auditoría de axiomas registra el uso heredado de \(\texttt{Lean.ofReduceBool}\) en las decisiones nativas del archivo. El certificado híbrido de orden ocho tiene su propio umbral y sus propios insumos.

## Cota universal por la vía híbrida

Para todo grafo simple finito libre de triángulos y todo vector de pesos no negativos de suma uno,

$$\beta(G,w)\le\frac{24773}{1000000}=0{,}024773.$$

El certificado usa las desigualdades físicas y los SOS de Eriksson, junto con dos instancias del descuento bipartito demostrado en esta investigación. Se usa el tope universal de Mantel $\rho\le1/2$. Bajo la hipótesis de una mitad mínima de coste superior al umbral, cada sumando tiene esperanza no negativa. Sin embargo, al expandir la combinación sobre los 410 tipos de ocho muestras iid, cada coeficiente es estrictamente negativo. El máximo exacto figura en el recibo y es aproximadamente $-8,55518816\cdot10^{-9}$. La transferencia al caso finito ponderado identifica un vértice de peso $w_v$ con una celda de esa medida. Promediar el perfil de compra dentro de cada celda conserva exactamente masa y energía. [Certificado híbrido](global/cert_hybrid_24773_1000000.json) · [Verificador](global/verify_hybrid.py) · [Recibo de 410 coeficientes](global/hybrid_24773_1000000_receipt.json) · [Hipótesis y transferencia](audit/AUDIT.md)

Las dos instancias reforzadas tienen $\delta=0$, $\kappa=1/2$, $\lambda=1/12$ y $\lambda=1/10$. Al restituir la penalización original conservando todos los multiplicadores, sólo quedan 232 de 410 coeficientes negativos y el máximo pasa a aproximadamente $+0,000050990335$. Las dos cuárticas específicas del certificado global compilaron también en Lean 4.21 con 10 y 11 intervalos racionales. El control físico comprobó 2.514 instancias en seis grafos bajo dos sistemas de pesos. El catálogo original, con sus multiplicadores reoptimizados de forma independiente, sí certifica $12387/500000=0,024774$. Se ha preservado una instancia que verifica el programa publicado sin modificación. El contraste con pesos fijos identifica la contribución de las nuevas filas en el certificado seleccionado. [Auditoría de las dos hipótesis bipartitas globales](audit/global24773_SCOPE.md) · [Instancia H6](audit/Global24773H6.lean) · [Instancia H3](audit/Global24773H3.lean) · [Ablación con pesos fijos](global/ablation_fixed_weights.json) · [Resultado global](global/RESULTS.md) · [Certificado en el formato original](global/cert_12387_500000.json) · [Verificación física de la nueva instancia](global/cross_24773_1000000.json)

El artículo principal enunció la cota con exponente 7.000.000. La suite congelada la deduce de los resultados ordinarios de corte de Balogh, Clemen y Lidický. El resultado híbrido mejora el umbral publicado por Eriksson en $27/1000000$ y proporciona una vía independiente a orden ocho. La cobertura de $489/20000$ continúa abierta. [Informe congelado](../arxiv_suite_v2/SUITE_V2_FINAL_REPORT.md)

## Resultados estructurales y regionales

- **Compra por precios.** En los dos bloques del $2K_2$ con masas totales de al menos media unidad, la compra proporcional óptima para cuatro cuotas se reduce a dos precios ordenados. Se trataron masas nulas, independencia del lado mayor, empates, complementos y las cuatro orientaciones. En un grafo de ocho vértices se obtiene $55/1764<155/4851$ en la misma raíz. [Demostración y optimizador](structural/RESULTS.md)
- **Contracción del discriminante.** Con $b=489/20000$, $\bar\rho=3197/10000$, $\delta=0$, $\kappa=1/8$ y $\lambda=1/4$, el coeficiente admisible baja de $9928/10417$ a $39532055/42668032$. El resto se verificó en diez intervalos racionales, con las mismas nueve coordenadas en el SDP. [Prueba](audit/AUDIT.md) · [Instancia Lean](audit/RegionalExample.lean)
- **Descuento sobre el residual.** Marcar las dos aristas conserva la energía entre dos clases independientes del antivecindario y proporciona una desigualdad de seis sitios. Se integró con los dos extremos regionales ya pagados para $Q/\rho$ y se formalizó el paso de la raíz a la suma finita. [Criterio y dominio](MATCHING_CRITERION.md)
- **Separación de leyes.** En el archivo del origen 43 se obtuvo una fila de partición con esperanza racional negativa. El puente verificó 12.300 desigualdades por columnas, 410 para cada una de las 30 entradas. Las 30 entradas representan 25 marginales coloreadas distintas. Además se certificó un radio positivo de variación total en torno a cada entrada, con todas las hipótesis de su caja. [Valores regionales](regional/adversaries.json) · [Puente](audit/bridge_receipt.json) · [Radios](regional/tv_receipt.json)
- **Adversario global.** En la distribución decimal publicada, normalizada exactamente, la probabilidad condicional de la arista libre en dos sucesos de seis sitios cae a lados opuestos de $1527/5141$. Ello contradice una única densidad física en ambas ramas. Se trata de un vector formal sobre 410 tipos. [Razones y residuos exactos](global/density_split.json)

El [recibo integrado](receipt.json) identifica la base histórica y las entradas de la verificación. La [lista de obligaciones](OPEN_OBLIGATIONS.md) especifica los pasos que siguen fuera de la cobertura actual.

