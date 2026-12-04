# Familia HC del certificado 243/10000

Las 14 filas HC del dual etiquetan seis raíces y utilizan dos vértices libres iid. Para cualquier grafo finito ponderado con matriz de adyacencia simétrica, capacidades no negativas de suma uno, \(\beta\ge243/10000\) y \(\rho\le3197/10000\), la esperanza de cada fila y la de su combinación con los pesos exactos del dual son no negativas. La expresión usa las mitades físicas del grafo concreto que define \(\beta\). Las raíces pueden coincidir. [Corte físico recibido](HCPhys.lean) · [Identidad de los dos sorteos](HCPair.lean) · [Esperanza de la fila etiquetada](HCConcrete.lean) · [Los 14 programas](HCRecipeData.lean) · [Reducción del certificado a las otras 36 filas](HCLedger.lean).

Para un tipo concreto de ocho sitios se permutan las ocho posiciones ya observadas. Todas las filas usan \(\ell=1/16\). Denotemos por \(M\) el número de permutaciones con la marca de seis raíces, por \(C\) el número de esas permutaciones con la arista libre monocolor y por \(S\) la suma sobre las mismas permutaciones del producto de los dos signos. Lean demuestra que el precio es exactamente
\[
  \frac{320000 C - 29851 M + 289664 S}{640000\cdot40320}.
\]
El programa entero del que se obtiene esta igualdad reconstruye la máscara de adyacencias a las raíces y lee el signo de su palabra. Los otros dos coeficientes incluyen tanto el descuento del presupuesto como la corrección por el desequilibrio. [Traducción del observable físico al programa entero](HCInteger.lean).

## Qué comprobó el kernel

Un certificado de permutaciones es suficiente si contiene todos los órdenes de las ocho etiquetas que pueden activar la marca. Se prueba exhaustividad ampliando las seis raíces una a una y descartando colisiones y pares incompatibles con la matriz de la marca. Las dos etiquetas libres completan los órdenes supervivientes. Se suma el valor del programa sobre la lista deduplicada. [Prueba del recorrido](HCCoverSearch.lean) · [Suma sobre la lista suficiente](HCSparse.lean).

En el tipo 365, sólo cuatro permutaciones contribuyen a HC0. El kernel verifica las cuatro permutaciones, la cobertura de las demás, el entero \(1039252\) y el precio \(259813/6451200000\). En los tipos 0, 5, 27, 201 y 409, todos los precios HC son cero. El argumento usa que las nueve marcas contienen una arista y un tercer vértice aislado de sus dos extremos. Estos cinco tipos prohíben el patrón en todos sus triples. El tipo 27 alcanza el máximo del certificado de \(0{,}0243\). En total se han cotejado 71 entradas individuales por esta vía. [Tipo 365](HCExample365.lean) · [Los cinco tipos excluidos por un triple](HCCompleteBipartite.lean).

El kernel comprueba también que la suma sobre las 40.320 permutaciones se descompone en 56 pares ordenados de posiciones libres y 720 permutaciones de las raíces. Para cada par, el precio depende sólo de la matriz de las seis raíces, las dos máscaras de vecindad de los vértices libres y su arista mutua. Se puede conjugar la matriz de raíz por una permutación si se aplican los mismos cambios a las dos máscaras. [Descomposición de las ocho posiciones](HCTwoSlots.lean) · [Perfil y comprobación de su soporte](HCProfiles.lean).

## Los dos recuentos exactos

El primer programa recorrió todas las permutaciones de ocho posiciones por representante y codificó directamente las quince adyacencias de las raíces. Los 5.740 precios originales coincidieron en aritmética racional. El soporte agregado de las nueve raíces distintas consta de 18.960 permutaciones. Contando cada aparición en las catorce palabras hay 27.720 contribuciones marcadas. [Auditor directo](hc_data.py) · [Recibo del recorrido completo](hc243_arithmetic_receipt.json) · [Testigos ordenados](hc_sparse_support.json).

El segundo programa distribuyó cada tipo en los 56 pares libres, identificó la matriz de raíz entre los 38 grafos de seis vértices y conjugó sus máscaras. Tras canonizar, sólo es preciso sumar los automorfismos del grafo de raíz cuando éste coincide con la marca. Los 22.960 pares produjeron 12.431 perfiles distintos, de los que 4.151 usan raíces que figuran en las catorce filas. La ausencia del tipo de raíz explica 3.862 ceros. Los 5.740 precios coinciden exactamente con el primer recorrido. Al evaluar las 36 filas restantes y los 14 pesos HC por vías distintas se recuperan los 410 precios del resto anterior con residuo cero. [Auditor por perfiles](hc_factorized.py) · [Recibo por perfiles](hc243_factorized_receipt.json) · [Las otras 36 filas](hc243_remaining36.json).

La producción completa de los 5.740 enteros se ha cotejado fuera del kernel. Queda llevar al kernel la validación masiva de las identificaciones de raíces y del precio en cada perfil. Queda también formalizar los 14 descuentos C086, las 8 compras BAL, las 5 filas de varianza en arista y las 9 filas nativas del resto. Las 360 filas Gram conservan su [recibo independiente y alcance](CATALOGUE_AND_GRAMS.md).

