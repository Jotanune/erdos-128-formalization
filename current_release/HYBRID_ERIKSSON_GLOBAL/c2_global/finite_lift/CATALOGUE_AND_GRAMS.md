# Exhaustividad en Lean de los 410 tipos y positividad de las 360 filas Gram de 0,0243

El kernel Lean 4.21.0 verifica que **todo grafo simple libre de triángulos con vértices etiquetados por \(\operatorname{Fin}(8)\)** es una permutación de uno de los 410 representantes concretos del certificado. En consecuencia, toda tupla de ocho muestras iid en un grafo finito ponderado tiene un representante de ese catálogo, también cuando se repite algún vértice. La suma de los pesos de los 410 tipos es uno para toda distribución de pesos reales no negativos de masa uno. [Teorema de representación](Coverage243.lean) · [Ley iid, colisiones y agrupación por tipo](FiniteIID.lean) · [Promedio sobre las 40.320 permutaciones](OrbitEight.lean).

Para pasar de \(n\) a \(n+1\), el teorema **induction_step** olvida el último vértice y elige una representación del resto por la hipótesis inductiva. La firma de vecindad del nuevo vértice se transporta por la permutación inversa, y la ausencia de triángulos prueba que la máscara es independiente. El paso finito comprueba el índice de destino, las dos identidades de la permutación y su inversa, y la igualdad de las matrices de adyacencia en cada par de posiciones. Anclar la plaza nueva y componer ambas permutaciones reconstituye el grafo original. El caso inicial tiene cero vértices. Un selector ejecutable recibe los bits de adyacencia del grafo y devuelve tanto su índice como la permutación certificada que lo identifica. [Selector ejecutable](ExecutableCatalogue243.lean). [Lema inductivo y predicados computables](CatalogueCore.lean) · [Las tablas en Lean](CatalogueData.lean).

| Orden de partida \(n\) | Tipos de partida | Máscaras independientes cubiertas | Tipos de llegada |
|---:|---:|---:|---:|
| 0 | 1 | 1 | 1 |
| 1 | 1 | 2 | 2 |
| 2 | 2 | 7 | 3 |
| 3 | 3 | 19 | 7 |
| 4 | 7 | 71 | 14 |
| 5 | 14 | 235 | 38 |
| 6 | 38 | 984 | 107 |
| 7 | 107 | 4.283 | 410 |

La exhaustividad se obtuvo por reducción dentro del kernel. Todos los bloques comprueban mediante **decide** el destino de cada máscara independiente y las adyacencias tras permutar sus plazas. El nivel final comprueba además la simetría, la diagonal nula y la ausencia de triángulos de las 410 matrices que definen los representantes. Un auditor aparte reprodujo las 5.602 transiciones a partir de los datos legibles. [Último nivel de cobertura](CataloguePassK7.lean) · [Validez de los 410 representantes](CataloguePassV8.lean) · [Auditor independiente de transiciones](verify_catalogue.py).

## El Gram entero de la entrega

El archivo del dual único de \(243/10000\) contiene 360 cuadrados ordinarios. Hay 5 direcciones con cero raíces, 83 con dos raíces, 203 con cuatro raíces y 69 con seis raíces. En cada caso se fijan el evento etiquetado de las raíces, la tabla que asigna a una extensión etiquetada su bandera, el vector entero firmado de coeficientes y el multiplicador racional no negativo. Las dos extensiones adicionales usan bloques de igual tamaño e independientes entre sí condicionalmente a las raíces. El formalismo comprende cualquier tamaño de raíz de esta entrega. Todos los programas reales tienen exactamente ocho posiciones. [Definición de la receta y prueba de un cuadrado](GramFamilyCore.lean) · [Las 360 direcciones concretas](GramFamilyData.lean) · [No negatividad de su suma](AllGrams243.lean).

El contador independiente enumera las raíces ordenadas y los subconjuntos de plazas libres para las dos extensiones. Restaura la multiplicidad de las ordenaciones internas por \((k!)^2\), donde \(k\) es el número de sitios libres de una extensión. Contrasta las 32.564.250 entradas enteras de las matrices de las familias activas. La contracción con los vectores concretos da 147.600 precios, uno para cada dirección y cada representante. La suma ponderada de los 360 precios Gram más la reproducción de las otras 50 filas coincide con el dual original en los 410 tipos, con residuo máximo exactamente cero. [Contador y comparación](gram_family.py) · [Recibo íntegro](gram_family_receipt.json) · [Precios Gram ponderados](gram_weighted_prices.json) · [Los 50 términos restantes](remainder_receipt.json).

El kernel comprueba también que las dos tablas racionales de componentes suman los 410 precios negativos originales. El teorema **typed_remainder** combina el muestreo iid, la exhaustividad y la positividad de las 360 recetas para trasladar cualquier contradicción pendiente al resto físico. La identificación semántica dentro del kernel de los 410 precios Gram agregados con los recuentos de permutaciones sigue respaldada por la verificación Python independiente. Para los 50 términos restantes siguen abiertas la identificación etiquetada en Lean y las derivaciones físicas que aún están en los comprobadores externos. Los 50 se reparten entre las compras HC (14), los descuentos C086 (14), las compras BAL (8), la varianza en arista (5) y las nueve entradas nativas de Eriksson. [Identidad de los dos libros de precios](LedgerParts243.lean) · [Integración de la receta Gram](Integrated243.lean).

## Reproducción y atribución

Se empleó el Lean 4.21.0 existente, un hilo, con 55 s de límite en Linux y 57 s en el supervisor por módulo. El manifiesto registra los códigos fuente, los objetos compilados, los tiempos y la auditoría de axiomas. Las fuentes conservan las atribuciones a Mathlib, a las entradas matemáticas del proyecto y a la numeración de Eriksson. El disparo finito usa **decide**; ninguna prueba añade axiomas. [Manifiesto reproducible](kernel_manifest.json) · [Auditoría de los artefactos](kernel_manifest.py) · [Aviso de licencia MIT, Copyright © 2026 Lluis Eriksson](../../sources/second/LICENSE).

