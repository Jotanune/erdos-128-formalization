# Cota universal estricta 477/20000

Para todo grafo simple finito libre de triángulos y todo vector de pesos reales no negativos de suma uno, la energía mínima β de una mitad física cumple **β < 477/20000 = 0,02385**. Se cuenta cada arista una vez. Una mitad asigna a cada sitio una masa entre cero y su peso, con suma total 1/2.

Si β≥477/20000, la mitad proporcional w/2 y Mantel implican 477/2500≤ρ≤1/2 para la densidad dirigida. En cada intervalo de la tabla, β≥477/20000 implica β≥s. Las cotas del coste de corte I se deducen bajo ese último umbral sobre el mismo grafo y la banda indicada. Las verificaciones racionales de ambos signos de la compra y sus dependencias se conservan en el depósito. [Pisos y comprobadores](cases_477d20000/FREEZE.json) · [Teorema de Balogh, Clemen y Lidický](https://arxiv.org/abs/2103.14179)

Para un grafo fijo, ocho posiciones muestreadas con reemplazo inducen uno de los 410 tipos sin triángulos. La esperanza de la suma de filas físicas con pesos positivos es no negativa bajo las hipótesis del programa. La misma esperanza es un promedio de los precios de los 410 tipos. El recuento por permutaciones acredita un máximo estrictamente negativo para cada programa. [Enumeración de tipos y cuadrados](../c2_global/finite_lift/CATALOGUE_AND_GRAMS.md) · [Métodos de Lluis Eriksson](https://github.com/lluiseriksson/erdos128-matching-intersection) · [Licencia MIT](ERIKSSON_MIT_LICENSE)

En los intervalos con dos ramas, z es la probabilidad de un conjunto S de tipos de cuatro posiciones. Un evento B de cuatro posiciones nuevas cumple E[1_S 1_B]=z P(B) en cualquier grafo fijo. Así, (z−t)P(B) es no negativo cuando z≥t y (t−z)P(B) es no negativo cuando z≤t. El umbral, S y la banda de densidad coinciden entre los dos programas. Las dos ramas incluyen la igualdad. Con máscara 26, S consiste en 2K₂, una arista con dos posiciones aisladas y P₄. [Prueba del caso occidental](../c2_marked/SCALAR_BRANCH.md) · [Eliminación en Lean](../c2_marked/FourCaseElimination.lean)

| Densidad dirigida | Umbral s | Piso del corte I | Programas | Mayores precios aproximados |
|---|---|---|---|---:|
| [19/100, 1243/5000] | 19/800 | 196871/5000000 | única | -3.718691e-05 |
| [1243/5000, 2131/8000] | 119/5000 | 78999/2000000 | única | -7.923771e-06 |
| [2131/8000, 22021/80000] | 119/5000 | 78999/2000000 | única | -1.15129e-06 |
| [22021/80000, 44753/160000] | 477/20000 | 3962471/100000000 | única | -3.153534e-06 |
| [44753/160000, 7/25] | 477/20000 | 3962471/100000000 | única | -4.142085e-06 |
| [7/25, 5683/20000] | 477/20000 | 799/20000 | única | -4.42061e-07 |
| [5683/20000, 1847/6400] | 477/20000 | 799/20000 | dos ramas, pivote 2048/4823 y máscara 26 | -2.380361e-08, -5.900765e-09 |
| [1847/6400, 291/1000] | 477/20000 | 799/20000 | única | -1.908783e-07 |
| [291/1000, 23443/80000] | 477/20000 | 799/20000 | única | -1.077141e-07 |
| [23443/80000, 189/640] | 477/20000 | 799/20000 | única | -1.651459e-07 |
| [189/640, 47597/160000] | 477/20000 | 799/20000 | única | -8.154562e-09 |
| [47597/160000, 299/1000] | 477/20000 | 799/20000 | única | -3.474582e-08 |
| [299/1000, 3/10] | 477/20000 | 799/20000 | única | -1.869461e-07 |
| [3/10, 301/1000] | 477/20000 | 799/20000 | única | -2.785777e-08 |
| [301/1000, 151/500] | 477/20000 | 799/20000 | única | -1.390341e-07 |
| [151/500, 379/1250] | 477/20000 | 1/25 | única | -2.95251e-10 |
| [379/1250, 761/2500] | 477/20000 | 1/25 | única | -1.91098e-07 |
| [761/2500, 49019/160000] | 477/20000 | 1997/50000 | única | -1.971985e-09 |
| [49019/160000, 617/2000] | 477/20000 | 7949/200000 | única | -6.014531e-09 |
| [617/2000, 4973/16000] | 477/20000 | 7949/200000 | única | -2.391506e-07 |
| [4973/16000, 313/1000] | 477/20000 | 7949/200000 | única | -4.463533e-07 |
| [313/1000, 50441/160000] | 477/20000 | 7949/200000 | única | -7.914655e-08 |
| [50441/160000, 3197/10000] | 477/20000 | 7949/200000 | única | -9.674549e-08 |
| [3197/10000, 8/25] | 477/20000 | 7949/200000 | única | -6.879181e-06 |
| [8/25, 13/40] | 477/20000 | 3962471/100000000 | única | -8.421294e-07 |
| [13/40, 33/100] | 477/20000 | 3962471/100000000 | única | -4.293543e-08 |
| [33/100, 67/200] | 477/20000 | 3962471/100000000 | única | -4.832319e-07 |
| [67/200, 17/50] | 477/20000 | 3962471/100000000 | única | -2.426792e-06 |
| [17/50, 7/20] | 477/20000 | 3962471/100000000 | única | -4.482099e-07 |
| [7/20, 7197/20000] | 119/5000 | 78999/2000000 | única | -5.595346e-06 |
| [7197/20000, 2/5] | 19/800 | 196871/5000000 | única | -3.169094e-05 |
| [2/5, 1/2] | 19/800 | 196871/5000000 | única | -0.001207278 |

La cobertura utiliza 32 intervalos y 33 programas, con 13530 precios racionales comprobados. El manifiesto custodia los valores exactos. Lean 4.21 ha compilado 33 de los 33 módulos de signos, el principio de bifurcación y parte del enlace del muestreo físico al catálogo. La conexión integral en Lean del grafo a todas las filas sigue abierta. [Depósito congelado](cases_477d20000/FREEZE.json)

[Familias de desigualdades activas y sus hipótesis](DEPENDENCIAS_477.md)
