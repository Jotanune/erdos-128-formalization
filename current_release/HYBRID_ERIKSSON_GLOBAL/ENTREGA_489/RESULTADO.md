# Cota estricta 489/20000 para mitades ponderadas

**Resultado matemático.** Para todo grafo simple finito libre de triángulos y todo vector de pesos no negativos de suma uno, existe un perfil de masa 1/2, acotado por esos pesos, cuya energía de aristas es estrictamente menor que 489/20000. La energía cuenta cada arista una vez. La demostración combina cinco reducciones físicas con un único certificado racional de orden ocho. La reconstrucción independiente identifica las 3.208 hojas de los 16 orígenes que cubre el certificado. [Dual congelado](fullH_dual.json) · [410 coeficientes](fullH_receipt.json) · [Cobertura por origen](COVERAGE_489.json)

## Reducción al dominio del certificado

Fijemos el grafo y sus pesos. Escribamos \(P=\sum_{uv\in E}w_uw_v\), \(\rho=2P\), \(i\) para la energía monocromática mínima entre todas las biparticiones y \(\beta\) para el mínimo sobre todas las mitades ponderadas. Si \(\beta\ge b=489/20000\), B03 da \(i>411/10000\). B05 excluye cualquier corte mínimo con orilla menor de masa \(x\le3/8\) o \(x\ge23/50\). B07 excluye \(x\ge4339/10000\) en el intervalo restante. Cada corte mínimo cumple así las hipótesis de B08, que da \(P>151/1000\). B09 fuerza \(i+(3/20)(P-151/1000)>2/47\). Por la parte de alta densidad del teorema de Balogh, Clemen y Lidický, \(\rho>3197/10000\) implicaría \(i\le1/25\). Las desigualdades se aplican al mismo vector de pesos. Se pueden eliminar los vértices de peso cero. [Cinco réplicas racionales y evidencia fuente](../margin/closure489/guards_replayed.json)

## Contradicción sobre ocho muestras

Tomemos ocho vértices iid según los pesos. Se permiten muestras repetidas. El grafo inducido en las ocho **posiciones** es simple y libre de triángulos, por lo que su ley \(p_H\) es una probabilidad sobre los 410 tipos enumerados. El muestreo iid de posiciones adicionales se factoriza también después de fijar las raíces. De ahí que una desigualdad física válida para cada tupla de raíces admita un multiplicador cuadrado de esperanzas de banderas con esas mismas raíces. Un indicador de tipo de raíces también es un multiplicador no negativo. [Enlace entre tipos y ley física](../audit/AUDIT.md)

Se usan 337 cuadrados ordinarios y nueve términos adicionales del catálogo basado en Eriksson. El descuento bipartito en los dos términos activos de dos raíces usa \(\rho\le3197/10000\). A ellos se añaden 56 términos, incluidos 36 cortes determinados por las firmas de adyacencia a seis raíces. Para cualquiera de esos cortes, \(z\) es el desequilibrio absoluto de masas, \(i_S\) su coste interior y \(I_S\) el indicador del patrón en las seis raíces. Las dos mitades físicas dan \(2b(1+z)^2\le i_S+zP\). Dado \(\ell>0\), se aplican \(P-4b\le3197/20000-4b\), la positividad de este último número y \(2\ell z\le z^2+\ell^2\). Tras multiplicar por \(I_S\) y promediar, quedan seis raíces y dos posiciones libres. [Prueba para el grafo finito y las marcas](../c2_physical/HCPhys.lean) · [Auditoría de 14.760 coeficientes](HC_columns_receipt.json)

Los demás términos regionales combinan compras en el antivecindario de una arista, un corte de ese residual y las cotas sobre \(i\) y \(\rho\). Se usaron los descuentos C060a, C086all y C086centre en su versión sin coste adicional de dispersión. Los multiplicadores son no negativos. Cada uno de los 402 sumandos tiene esperanza no negativa bajo las hipótesis anteriores. Los seis grafos de control se comprobaron con pesos uniformes y con pesos desiguales. [Demostración por familia](../c2_global/RESULTS.md) · [Pruebas físicas](../c2_global/physical_gate.json) · [Réplicas de los contadores](independent_tables.json)

La expansión racional de la suma da \(\sum_H p_H L_H\), con

\[
 \max_H L_H =
 -\frac{1803158028669216925853465790128352641}
 {451036364800000000000000000000000000000000}<0 .
\]

Esto contradice su esperanza no negativa y prueba \(\beta<b\). El máximo se alcanza en el tipo 27 con la numeración del verificador. Los 346 términos del primer grupo se volvieron a enumerar en las 410 columnas con el núcleo de permutaciones de Eriksson. Coincidieron fracción por fracción. [Segundo contador](external_counter_fullH.json) · [Programa independiente](../c2_marked/recheck_eriksson.py) · [Licencia MIT](ERIKSSON_MIT_LICENSE)

## Estado de Lean y reproducción

Lean 4.21 comprueba el signo de las 410 entradas, las dos cuárticas de descuento, el corte físico marcado y lemas de presupuesto en una arista. La derivación fila a fila del funcional finito se comprueba por enumeración racional independiente. La traducción completa desde las definiciones de grafos hasta el enunciado universal en un único teorema Lean sigue en curso. Los módulos históricos que expresan B05, B07, B08 o B09 mediante una implicación recibida requieren su justificación física y aritmética. [Signos en Lean](Columns489.lean) · [Descuento lineal](ContractionLinear.lean) · [Descuento cuadrático](ContractionSquare.lean) · [Presupuestos de arista](../c2_global/EdgeBudgets.lean)

Desde el directorio de investigación, `python -B c2_global/replay.py fullH` reconstruye el funcional, `python -B c2_marked/recheck_eriksson.py fullH` contrasta su parte de Eriksson y `python -B ENTREGA_489/verify_coverage.py` compara los archivos congelados y los identificadores del bosque original. [SHA-256 del depósito regional](BAND_FREEZE.json)

