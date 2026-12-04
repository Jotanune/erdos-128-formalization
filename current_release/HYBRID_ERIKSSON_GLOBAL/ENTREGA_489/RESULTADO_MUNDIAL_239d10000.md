# Cota universal estricta 239/10000

Para cualquier grafo finito simple libre de triángulos con pesos reales no negativos de suma uno, la energía mínima de una mitad física cumple **β < 239/10000 = 0,0239**. La energía cuenta cada arista una vez. Una mitad asigna a cada vértice una masa entre cero y su peso, con suma 1/2.

Supongamos β≥239/10000. El perfil proporcional w/2 cuesta ρ/8 y Mantel da ρ≤1/2. Esto sitúa la densidad dirigida en [239/1250,1/2]. Cada fila de la tabla certifica una contradicción bajo β≥s con s≤239/10000. Se aplica al mismo grafo físico en todo el intervalo indicado. El primer intervalo puede prolongarse por debajo de la densidad mínima necesaria.

El lema físico de piso de corte a 239/10000 se aplica porque una violación del umbral propuesto implica β≥239/10000. Cada corte del grafo tiene coste superior a 198749/5000000. Esto habilita las filas de mínimo corte y, en el antivecindario común de una arista, la combinación con el teorema publicado de Balogh, Clemen y Lidický. Las dos colas también están cubiertas por programas racionales. [Piso físico desde el grafo](../margin/closure489/Floor2390.lean) · [Mayorantes residuales](../c2_marked/RESIDUAL_LINES.md) · [Artículo sobre el corte máximo](https://arxiv.org/abs/2103.14179)

| Densidad dirigida | Umbral de las filas | Sumandos | Mayor precio, aproximación |
|---|---|---:|---:|
| [239/1250, 1243/5000] | 239/10000 | 401 | -9.89579502e-06 |
| [1243/5000, 2131/8000] | 239/10000 | 410 | -1.18529932e-05 |
| [2131/8000, 22021/80000] | 239/10000 | 409 | -1.8900151e-06 |
| [22021/80000, 44753/160000] | 239/10000 | 410 | -1.79360637e-06 |
| [44753/160000, 5683/20000] | 239/10000 | 410 | -8.10300124e-07 |
| [5683/20000, 1847/6400] | 239/10000 | 410 | -4.9449914e-07 |
| [1847/6400, 23443/80000] | 239/10000 | 410 | -7.91589253e-08 |
| [23443/80000, 47597/160000] | 239/10000 | 410 | -1.57624426e-09 |
| [47597/160000, 3/10] | 239/10000 | 410 | -7.96532127e-08 |
| [3/10, 12077/40000] | 239/10000 | 408 | -4.26261707e-09 |
| [12077/40000, 49019/160000] | 239/10000 | 409 | -2.60151673e-07 |
| [49019/160000, 4973/16000] | 239/10000 | 406 | -3.44019475e-07 |
| [4973/16000, 50441/160000] | 239/10000 | 405 | -1.26930095e-06 |
| [50441/160000, 3197/10000] | 239/10000 | 403 | -3.41369414e-08 |
| [3197/10000, 8/25] | 239/10000 | 402 | -1.49972768e-07 |
| [8/25, 13/40] | 239/10000 | 403 | -2.81619382e-07 |
| [13/40, 33/100] | 239/10000 | 402 | -1.37267644e-06 |
| [33/100, 17/50] | 239/10000 | 397 | -1.11261806e-06 |
| [17/50, 7/20] | 239/10000 | 394 | -1.56286461e-06 |
| [7/20, 7197/20000] | 239/10000 | 363 | -1.18453081e-05 |
| [7197/20000, 2/5] | 239/10000 | 327 | -5.27605033e-06 |
| [2/5, 1/2] | 239/10000 | 203 | -0.000973707637 |

Los intervalos centrales indicados en el manifiesto usan también los pisos 997/25000, 1/25. El lema de dos raíces con una cota superior para la densidad da estos pisos mediante dos subdivisiones racionales independientes que cubren el continuo. [Derivación y recibos por dominio](../c2_physical/next/cheap_improve/DENSITY_PROOFS.md)

En la última banda se utilizaron dos certificados auxiliares para el estadístico de cuatro vértices con valores (0,14,7,28,21,11,4). Prueban que su media Z pertenece a (16907/1250,140059/10000) cuando β≥19/800, 47597/160000≤ρ≤12077/40000 y el coste de todos los cortes es al menos 3947/100000. En el uso a 239/10000 se satisfacen las tres hipótesis. Dos muestras independientes de cuatro posiciones dan el producto (Z−16907/1250)(140059/10000−Z)≥0. Las dos combinaciones auxiliares sólo usan filas físicas anteriores. La cobertura del tramo se prueba con un certificado distinto que utiliza ese producto. [Dos certificados auxiliares](../c4_master/anchors/2bdebaa4573ae228d2d1ee9a347196926789d118b5fbc3835f8f8cc8155ea27d.json) · [Identidad de ocho muestras en Lean](../c2_marked/BootstrapFour.lean)

Para cada tramo, el precio esperado por un grafo admisible es una suma de desigualdades físicas con multiplicadores positivos. Al muestrear ocho vértices con reemplazo la misma esperanza es un promedio de los 410 precios tabulados. Los 9020 signos son estrictamente negativos. Los programas independientes reprodujeron las fracciones. Los vértices físicos repetidos se admiten en las ocho posiciones. [Datos y hashes](world_239d10000/FREEZE.json) · [Enumeración formal de los 410 tipos](../c2_global/finite_lift/CATALOGUE_AND_GRAMS.md)

En la cadena elegida aparecen 211 cuadrados con un corte binario condicionado por cuatro raíces y 21 con cuotas fraccionarias. Un ensayo independiente comprueba que una cuota interior separa una de las marginales para la cual todos los cortes binarios de esa misma dirección tienen precio positivo. La necesidad de cada familia para obtener la cota se estudia por ablación. [Precio con cuota](../c2_marked/FRACTIONAL_ROOTED_CUTS.md) · [Controles físicos y recuento de 11.070 coeficientes](../c4_master/fractional_root_gate.json)

Lean 4.21 ha compilado 22 de los 22 módulos de signos de esta entrega. Compila también la positividad de las nuevas compras condicionadas y el catálogo de ocho posiciones. El enlace completo en Lean entre las construcciones físicas, los conteos de todas las filas y la cota universal permanece abierto. El núcleo de conteo original y las compras de Lluis Eriksson se reutilizan con licencia MIT. [Compras formales](../c2_marked/FractionalRootedSquare.lean) · [Licencia](ERIKSSON_MIT_LICENSE) · [Repositorio de Eriksson](https://github.com/lluiseriksson/erdos128-matching-intersection)
