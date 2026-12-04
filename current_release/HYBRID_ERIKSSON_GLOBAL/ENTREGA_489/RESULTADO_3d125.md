# Cota universal estricta 3/125

Para todo grafo finito simple libre de triángulos y todo vector de pesos reales no negativos de suma uno, la energía mínima de una mitad física satisface **β < 3/125 = 0,024**. La energía cuenta cada arista una vez.

El descuento estricto probado para el corte barato implica que un supuesto contraejemplo tendría todos sus cortes de coste interno mayor que 1/25.
Las dos colas de densidad de Balogh, Clemen y Lidický sitúan su densidad dirigida en (1243/5000,3197/10000). En cada uno de los intervalos cerrados de la tabla, el promedio de desigualdades físicas con multiplicadores no negativos tendría que ser no negativo. La ley de ocho muestras independientes del mismo grafo es una distribución de probabilidad sobre 410 tipos y todos los precios de esa combinación son estrictamente negativos. Esto da la contradicción. [Reducción a pesos reales](../margin/closure489/PrintedBCL.lean) · [Artículo sobre cortes](https://arxiv.org/abs/2103.14179)

| Extremo inferior | Extremo superior | Sumandos | Mayor precio, aproximación |
|---:|---:|---:|---:|
| 1243/5000 | 2131/8000 | 409 | -1.463029154e-05 |
| 2131/8000 | 22021/80000 | 409 | -4.357607261e-06 |
| 22021/80000 | 44753/160000 | 409 | -1.380958084e-06 |
| 44753/160000 | 5683/20000 | 409 | -2.507083327e-07 |
| 5683/20000 | 1847/6400 | 410 | -1.309865741e-06 |
| 1847/6400 | 23443/80000 | 410 | -3.774341599e-07 |
| 23443/80000 | 47597/160000 | 410 | -7.781575511e-07 |
| 47597/160000 | 12077/40000 | 409 | -9.434974818e-07 |
| 12077/40000 | 4973/16000 | 406 | -6.408590166e-07 |
| 4973/16000 | 50441/160000 | 402 | -1.504794318e-06 |
| 50441/160000 | 3197/10000 | 400 | -1.464634577e-08 |

Se cotejaron 4510 fracciones con los recuentos independientes. Las filas cut_R usan además el apartado 1.2(a) de Balogh, Clemen y Lidický en el subgrafo residual de cada arista, con coste interno a lo sumo 2·w(R)²/47. Los apartados 1.2(b,c) intervienen en las dos colas de densidad. El certificado utiliza la enumeración y parte de las compras de Lluis Eriksson, las compras en el antivecindario y las nuevas compras condicionadas y restricciones de densidad. Cada fila se puede identificar por su etiqueta en el dual de su intervalo. [Certificados, máximos exactos y SHA-256](global_3d125/FREEZE.json) · [Verificación independiente](../c2_marked/verify_c4_slab.py) · [Licencia MIT](ERIKSSON_MIT_LICENSE)

Lean 4.21 comprueba los signos de las tablas depositadas, el cálculo con muestras independientes y los cuadrados de banderas con peso de densidad. Parte de la identificación entre las compras físicas y las tablas se verifica mediante programas racionales externos al núcleo de Lean. [Cálculo con raíces](../c2_global/finite_lift/RootedIID.lean) · [Localización de cuadrados](../c2_marked/DensityLocalizer.lean) · [Obligaciones](../OPEN_OBLIGATIONS.md)
