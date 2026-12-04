# Prueba de 0,0244 mediante un único certificado de orden ocho

Para cada grafo finito ponderado libre de triángulos, si \(\beta\ge61/2500\) entonces el teorema 69.1 del proyecto fuerza \(i>1/25\), pues \(61/2500>3/125\). Por las partes (b,c) del teorema 2 de Balogh–Clemen–Lidický, la densidad ordenada de aristas satisface \(1243/5000\le \rho\le3197/10000\). La transferencia de estas afirmaciones conserva los pesos reales. El mismo corte óptimo define el coste \(i\) en ambas afirmaciones. [Resultado recibido](../../../Investigacion_Posterior/COTA_UNIVERSAL_Y_PRECIOS.tex) · [Artículo BCL](https://arxiv.org/abs/2103.14179).

En esta banda, para \(\beta\ge61/2500\) y \(i\ge1/25\), la combinación de 410 términos de ocho sitios tiene esperanza no negativa. Sus coeficientes en los 410 grafos inducidos libres de triángulos pesan por su ley física de ocho muestras iid. Los 410 son estrictamente negativos. Su máximo es \(-3506515136714655423206549193498122309/35071719424000000000000000000000000000000000\), en el tipo 11. Esto da una contradicción y \(\beta<61/2500=0,0244\). Se usa el mismo dual en toda la banda. [Dual entero y racional](c3w_dual.json) · [410 residuos exactos](c3w_receipt.json).

El SHA-256 del dual es `8d6e275b69fef202ed057949cbf6a58fde8bb374ed03a6279aed465ab7a7c5ab`. La reproducción de los precios y las sumas se ejecuta con `python -B replay_c3.py c3w 61/2500 1243/5000 3197/10000`. Incluye los descuentos centrados C060/C084/C086, el corte en el residual con BCL 2(a), cuadrados de banderas, las reglas de mitades de Eriksson, las mitades proporcionales con seis raíces y cinco términos de compras por brazos. Toda fila de corte directo utiliza únicamente \(i\ge1/25\). Las tablas de gramianas y los códigos originales conservan la atribución MIT de Eriksson. [Alcance de las filas](../RESULTS.md) · [Fuentes fijadas](../../sources/second/) · [Cinco brazos](../../c2_physical/next/).

| Programa en la misma banda mundial | Último techo exacto | Tipos con coeficiente no negativo |
|---|---:|---:|
| C2, antes de incorporar los dos brazos | \(+7,4875269640\cdot10^{-7}\) | 410 |
| C3, incorporando los brazos 4+4 y 5+3 | \(-9,9981272498\cdot10^{-8}\) | 0 |

El procedimiento anterior agotó 22 maestros, equivalentes a 21 separaciones intermedias. El contrato de lanzamiento decía 20 separaciones y se corrigió mientras se conservaba el último testigo. C3 alcanzó el signo en 4 maestros. Esta comparación describe una búsqueda con herencia de precios y no mide el efecto de cada brazo con todos los demás precios congelados. [Control C2](global488_receipt.json) · [Traza C3](c3w.json).

## Compra centrada a partir de un conjunto independiente

Sea \(A\) independiente y \(a=w(A)\). En un contraejemplo con \(\beta>0\) se cumple \(a<1/2\). Ponemos \(B=V\setminus A\), \(m=1-a\), \(h=1-2a\) y \(q=h/(1+h)\). El coste monocromático es \(e_B\), la energía sin orden de \(B\). Si una compra centrada en \(B\) de cuota \(q m\) ahorra \(g\) sobre \(q^2 e_B\), su complemento ahorra el mismo \(g\). Las mitades \(A+\text{compra}\) y \(B-\text{compra}\) dan \(2\beta(1+h)^2\le e_B+hP-2(1+h)^2g\). En efecto, el coste de cada mitad tiene descuento \(g\); la media de pesos \(1/(2+2h),(1+2h)/(2+2h)\) produce la desigualdad indicada.

Por C084 en la masa normalizada \(B\), el gasto esperado es a lo sumo \((8/27)q^3m^2\). Como \(m=(1+h)/2\), se obtiene para todo \(A\) independiente y \(\beta\ge b>0\)
\[
 e_B+hP-2b(1+h)^2-2h^2e_B+\frac4{27}(h^3+h^4)\ge0 .
\]
Usar \(A\subseteq N(v)\) seleccionada por la firma de cuatro raíces permite promediar esta fila con sólo cuatro muestras extra. Los controles comprueban 1.284 conjuntos independientes en seis grafos y dos asignaciones de pesos con \(\beta\) exacta. La búsqueda encontró holgura positiva en todas las firmas ensayadas contra el último primal 488. La menor de la familia cúbica es \(231437035913612482202723/1417500000000000000000000000\), aproximadamente \(0,00016327\). Este catálogo queda fuera del certificado final. [Falsación](independent_offer_probe.json) · [Testigos](independent_gate.json).

