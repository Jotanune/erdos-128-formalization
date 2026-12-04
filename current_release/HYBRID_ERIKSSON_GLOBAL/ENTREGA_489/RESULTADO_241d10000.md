# Cota universal estricta 241/10000

Para todo grafo finito simple libre de triángulos y todo vector de pesos reales no negativos de suma uno, la energía mínima de una mitad física satisface **β < 241/10000 = 0,0241**. La energía cuenta cada arista una vez.

Un supuesto contraejemplo tendría todos sus cortes de coste interno mayor que 1/25. Esto se deduce del teorema del corte barato porque el umbral excede 3/125.
Las dos colas de densidad de Balogh, Clemen y Lidický sitúan su densidad dirigida en (1243/5000,3197/10000). En cada uno de los intervalos cerrados de la tabla, el promedio de desigualdades físicas con multiplicadores no negativos tendría que ser no negativo. La ley de ocho muestras independientes del mismo grafo es una distribución de probabilidad sobre 410 tipos y todos los precios de esa combinación son estrictamente negativos. Esto da la contradicción. [Reducción a pesos reales](../margin/closure489/PrintedBCL.lean) · [Artículo sobre cortes](https://arxiv.org/abs/2103.14179)

| Extremo inferior | Extremo superior | Sumandos | Mayor precio, aproximación |
|---:|---:|---:|---:|
| 1243/5000 | 5683/20000 | 410 | -6.869638292e-06 |
| 5683/20000 | 23443/80000 | 410 | -1.729057785e-06 |
| 23443/80000 | 47597/160000 | 408 | -1.234868929e-06 |
| 47597/160000 | 12077/40000 | 407 | -7.258576865e-07 |
| 12077/40000 | 49019/160000 | 405 | -8.248920826e-07 |
| 49019/160000 | 4973/16000 | 404 | -1.317567036e-06 |
| 4973/16000 | 3197/10000 | 403 | -2.358673218e-07 |

Se cotejaron 2870 fracciones con los recuentos independientes. Las filas cut_R emplean también el apartado 1.2(a) de Balogh, Clemen y Lidický en el antivecindario común de una arista, con coste interno a lo sumo 2·w(R)²/47. El certificado utiliza la enumeración y parte de las compras de Lluis Eriksson, las compras en el antivecindario y las nuevas compras condicionadas y restricciones de densidad. Cada fila se puede identificar por su etiqueta en el dual de su intervalo. [Certificados, máximos exactos y SHA-256](global_241d10000/FREEZE.json) · [Verificación independiente](../c2_marked/verify_c4_slab.py) · [Licencia MIT](ERIKSSON_MIT_LICENSE)

Lean 4.21 comprueba los signos de las tablas depositadas, el cálculo con muestras independientes y los cuadrados de banderas con peso de densidad. Parte de la identificación entre las compras físicas y las tablas se verifica mediante programas racionales externos al núcleo de Lean. [Cálculo con raíces](../c2_global/finite_lift/RootedIID.lean) · [Localización de cuadrados](../c2_marked/DensityLocalizer.lean) · [Obligaciones](../OPEN_OBLIGATIONS.md)
