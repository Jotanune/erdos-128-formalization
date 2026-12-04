# Cota universal estricta 191/8000

Para cualquier grafo finito simple libre de triángulos con pesos reales no negativos de suma uno, la energía mínima de una mitad física cumple **β < 191/8000 = 0,023875**. La energía cuenta cada arista una vez. Una mitad asigna a cada vértice una masa entre cero y su peso, con suma 1/2.

Supongamos β≥191/8000. El perfil proporcional w/2 cuesta ρ/8 y Mantel da ρ≤1/2. Esto sitúa la densidad dirigida en [191/1000,1/2]. Cada fila de la tabla certifica una contradicción bajo β≥s con s≤191/8000. Se aplica al mismo grafo físico en todo el intervalo indicado. El primer intervalo puede prolongarse por debajo de la densidad mínima necesaria.

Cada combinación que usa el coste mínimo se aplica con el piso, el umbral y la banda de densidad consignados para ese tramo. Los pisos uniformes se deducen de las compras de dos raíces; los pisos regionales utilizan además la minimalidad del corte bajo un cambio de orilla. De β≥191/8000 se deduce β≥s para cada umbral s de la tabla. El teorema publicado de Balogh, Clemen y Lidický interviene también sobre el antivecindario de una arista cuando se usa su mayorante residual. [Pisos uniformes](../margin/closure489/UNIFORM_CUT_FLOORS.md) · [Instancias inferiores](../c2_marked/intermediate_floors.json) · [BCL](https://arxiv.org/abs/2103.14179)

| Densidad dirigida | Umbral de las filas | Sumandos | Mayor precio, aproximación |
|---|---|---:|---:|
| [19/100, 1243/5000] | 19/800 | 402 | -3.71869105e-05 |
| [1243/5000, 2131/8000] | 477/20000 | 409 | -1.29462377e-05 |
| [2131/8000, 22021/80000] | 477/20000 | 409 | -4.21125854e-06 |
| [22021/80000, 44753/160000] | 477/20000 | 410 | -3.15353424e-06 |
| [44753/160000, 5683/20000] | 191/8000 | 410 | -1.51018065e-07 |
| [5683/20000, 1847/6400] | 191/8000 | 410 | -6.12078457e-07 |
| [1847/6400, 23443/80000] | 191/8000 | 410 | -1.58642111e-07 |
| [23443/80000, 47597/160000] | 191/8000 | 410 | -1.14111233e-07 |
| [47597/160000, 3/10] | 191/8000 | 410 | -1.36580819e-07 |
| [3/10, 12077/40000] | 191/8000 | 409 | -4.11248322e-07 |
| [12077/40000, 151/500] | 191/8000 | 408 | -2.98736864e-07 |
| [151/500, 761/2500] | 191/8000 | 409 | -8.76585126e-09 |
| [761/2500, 49019/160000] | 191/8000 | 408 | -1.02852266e-07 |
| [49019/160000, 4973/16000] | 191/8000 | 407 | -1.86620653e-08 |
| [4973/16000, 50441/160000] | 191/8000 | 406 | -2.03192259e-07 |
| [50441/160000, 3197/10000] | 191/8000 | 406 | -8.20307544e-07 |
| [3197/10000, 8/25] | 191/8000 | 400 | -1.24371891e-06 |
| [8/25, 13/40] | 191/8000 | 401 | -6.27855571e-07 |
| [13/40, 33/100] | 191/8000 | 402 | -1.92553758e-07 |
| [33/100, 17/50] | 191/8000 | 399 | -4.5414429e-06 |
| [17/50, 7/20] | 191/8000 | 393 | -9.07577957e-06 |
| [7/20, 7197/20000] | 191/8000 | 364 | -1.21067722e-05 |
| [7197/20000, 2/5] | 19/800 | 323 | -3.16909429e-05 |
| [2/5, 1/2] | 19/800 | 172 | -0.00120727751 |

Los intervalos centrales indicados en el manifiesto usan también los pisos 199/5000, 7963/200000, 1997/50000. El lema de dos raíces con una cota superior para la densidad da estos pisos mediante dos subdivisiones racionales independientes que cubren el continuo. [Derivación](../c2_physical/next/cheap_improve/DENSITY_PROOFS.md) · [Recibos por dominio usados en esta entrega](world_191d8000/FREEZE.json)

Para cada tramo, el precio esperado por un grafo admisible es una suma de desigualdades físicas con multiplicadores positivos. Al muestrear ocho vértices con reemplazo la misma esperanza es un promedio de los 410 precios tabulados. Los 9840 signos son estrictamente negativos. Los programas independientes reprodujeron las fracciones. Los vértices físicos repetidos se admiten en las ocho posiciones. [Datos y hashes](world_191d8000/FREEZE.json) · [Enumeración formal de los 410 tipos](../c2_global/finite_lift/CATALOGUE_AND_GRAMS.md)

En la cadena elegida aparecen 433 cuadrados con un corte binario condicionado por cuatro raíces y 55 con cuotas fraccionarias. Un ensayo independiente comprueba que una cuota interior separa una de las marginales para la cual todos los cortes binarios de esa misma dirección tienen precio positivo. La necesidad de cada familia para obtener la cota se estudia por ablación. [Precio con cuota](../c2_marked/FRACTIONAL_ROOTED_CUTS.md) · [Controles físicos y recuento de 11.070 coeficientes](../c4_master/fractional_root_gate.json)

Lean 4.21 ha compilado 24 de los 24 módulos de signos de esta entrega. Compila también la positividad de las nuevas compras condicionadas y el catálogo de ocho posiciones. El enlace completo en Lean entre las construcciones físicas, los conteos de todas las filas y la cota universal permanece abierto. El núcleo de conteo original y las compras de Lluis Eriksson se reutilizan con licencia MIT. [Compras formales](../c2_marked/FractionalRootedSquare.lean) · [Licencia](ERIKSSON_MIT_LICENSE) · [Repositorio de Eriksson](https://github.com/lluiseriksson/erdos128-matching-intersection)
