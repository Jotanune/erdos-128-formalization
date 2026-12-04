# Cota universal estricta 243/10000

Para todo grafo simple finito libre de triángulos y todo vector de pesos reales no negativos de suma uno, la energía mínima de una mitad física es estrictamente menor que **243/10000 = 0,0243**. Se verificaron dos demostraciones por certificados. Una usa cuatro intervalos de densidad y la otra un solo funcional. Las dos usan la identidad de muestreo iid del grafo original y admiten muestras repetidas.

## Cómo se reduce a cuatro intervalos

Si β≥243/10000, entonces β>3/125. El teorema del corte barato implica que cada corte tiene energía monocromática >1/25. El teorema de Balogh, Clemen y Lidický en las colas de densidad, transferido por blow-up y continuidad a pesos reales, sitúa la densidad dirigida ρ en (1243/5000,3197/10000). El puente en Lean parte de las dos cláusulas publicadas para grafos ordinarios y trata los dos extremos. [Teorema recibido sobre cortes](https://arxiv.org/abs/2103.14179) · [Puente físico en Lean](../margin/closure489/PrintedBCL.lean)

| Intervalo cerrado de ρ | Sumandos | Máximo racional expresado en decimal |
|---|---:|---:|
| [1243/5000, 5683/20000] | 407 | -8.0799343744e-06 |
| [5683/20000, 12077/40000] | 409 | -6.7384600513e-07 |
| [12077/40000, 4973/16000] | 402 | -2.6535531118e-06 |
| [4973/16000, 3197/10000] | 399 | -2.4012620017e-06 |

Cada línea combina desigualdades físicas y cuadrados con multiplicadores racionales no negativos. Las compras en una arista, los cortes definidos por las seis raíces, la cota 1/25 para el precio de cada corte y las dos cotas locales de densidad se aplican al mismo grafo. En cada intervalo, los 410 coeficientes del polinomio resultante son estrictamente negativos. Al promediar por la ley de ocho muestras se obtiene la contradicción. El segundo contador obtuvo las mismas 1.640 fracciones al reconstruir la parte de Eriksson desde su núcleo original y las filas adicionales desde sus definiciones. [Fuentes, certificados, máximos exactos y SHA-256](global_243d10000/FREEZE.json) · [Verificador independiente](../c2_marked/verify_slab.py)

## Comprobación por un solo certificado

El certificado único de 0,0244 usa cinco filas de las dos compras por separado. Su máximo es −9,99812725·10⁻⁸. A 0,0243, el certificado único combina ocho filas de esa familia reforzadas por interpolación de las dos densidades extremas. El máximo de sus 410 coeficientes es −65196933824402981029661089/350000000000000000000000000000000. Un segundo contador reprodujo las 3.280 entradas de estas ocho filas. [Recibo a 0,0244](c3w/c3w_receipt.json) · [Recibo a 0,0243](c3w243/c3w243_receipt.json) · [Segundo contador](c3w243/c3w243_independent_columns.json)

La enumeración y los certificados preservan la atribución a Lluis Eriksson y la licencia MIT del código reutilizado. Los descuentos del residual usan C060/C084/C086 y las entradas ordinarias de particiones de Balogh, Clemen y Lidický. Los módulos Lean cubren el corte barato, la transferencia de las dos colas, las compras físicas y distintos cálculos de signos. La formalización en un solo teorema Lean que relacione el grafo original con todos los coeficientes sigue abierta. [Entradas de particiones](https://arxiv.org/abs/2203.15764) · [Licencia](ERIKSSON_MIT_LICENSE)
