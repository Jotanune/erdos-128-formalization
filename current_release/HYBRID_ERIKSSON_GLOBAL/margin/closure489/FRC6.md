# Seis raíces, dos muestras libres y compra de cuota variable

Se obtuvieron 139 políticas racionales de ocho sitios que separan al menos una marginal adversaria. Hay 147 evaluaciones negativas dentro de las cuatro instantáneas y los dos umbrales, con 60.270 coeficientes vueltos a contar. Todas las separaciones promovidas usan la compra HC. Este ensayo excluye distribuciones de prueba concretas. La exclusión de una banda o de un umbral universal exige un certificado dual que incorpore estas filas.

## Antecedentes y comparación directa

Balogh, Clemen y Lidický asignan a cada firma de vecindad de una raíz etiquetada una probabilidad de inclusión en un corte. Su §2.1 particulariza el método al ciclo de cuatro vértices con dos hojas en vértices consecutivos, y al emparejamiento inducido de tres aristas. Ya planteaban su posible uso para la conjetura de la mitad escasa. Nuestro catálogo reutiliza esa construcción. La aportación comprobada aquí es su combinación con la penalización física de balance de las mitades ponderadas, la optimización racional de la cuota vacía en estas marginales y la separación estricta frente a todas las políticas binarias de algunos tipos y parámetros determinados. [Balogh, Clemen y Lidický, *Max Cuts in Triangle-free Graphs*, §2.1, pp. 3–4](https://arxiv.org/pdf/2103.14179).

En la numeración cero-inicial lexicográfica de las aristas, el tipo **23**, máscara **23184**, tiene 20 firmas. La correspondencia de los vértices de BCL con los índices canónicos es (4,5,2,3,1,0). El tipo **1**, máscara **656**, tiene 27 firmas. Numerando las aristas de BCL (0,1),(2,3),(4,5), la correspondencia es (0,5,1,4,2,3). El corte recursivo del emparejamiento da la orilla del primer extremo adyacente de la primera arista tocada. La firma vacía se reparte por mitades. La simetría del emparejamiento elimina las elecciones de orden y orientación tras desmarcar las raíces.

En el texto publicado en arXiv v1, la descripción de la asignación dirigida al Clebsch usa el vértice 1 en ambos lados y omite el 0. La figura 1 muestra el corte de un grafo de dieciséis vértices y el esquema tiene veinte firmas. Así, incluso una copia etiquetada concreta deja cuotas universales sin determinar. El ejemplo reconstruido en nuestro archivo tiene catorce firmas observadas y seis ausentes, y alcanza el mínimo exacto de ocho aristas internas en el Clebsch. El archivo distingue sus extensiones elegidas por nosotros, la regla recursiva explícita del emparejamiento y la optimización sobre los dos tipos. [Fuente primaria y figura 1](https://arxiv.org/pdf/2103.14179#page=4).

| Marginal a 119/5000 | MC recursivo 3K₂ | Mejor precio ensayado en el tipo 1, con HC o MC | Mejor precio ensayado en el tipo 23, con HC o MC |
|---|---:|---:|---:|
| Cuártica oeste | +3,531·10⁻⁷ | −1,548·10⁻⁶ | −2,523·10⁻⁷ |
| Cuártica este | +4,160·10⁻⁷ | −3,191·10⁻⁸ | −1,202·10⁻⁷ |
| Escalón oeste 1 | +7,658·10⁻⁷ | +1,749·10⁻⁷ | −1,072·10⁻⁷ |
| Escalón oeste 2 | +6,668·10⁻⁷ | +1,206·10⁻⁷ | −9,406·10⁻⁸ |

Los precios exactos, los modos separados y el segundo umbral están en `frc6_BCL_comparison.json`. Esta comparación identifica la procedencia de las raíces. El precio de una sola fila puede incluir el factor de probabilidad del tipo en cuestión y depende de la normalización.

## Desigualdades físicas y alcance

Sea un grafo finito simple libre de triángulos, con capacidad positiva o nula y masa total uno. Condicionalmente a seis extracciones iid ordenadas y su tipo inducido, asígnese a cada firma un signo real g en [−1,1]. Las dos orillas fraccionarias son s=(1+g)w/2 y w−s. La esperanza sobre dos muestras libres u,v de A(u,v)(1+g(u)g(v))/4 coincide con i=E(s)+E(w−s), contando aristas sin orientación en E. El término m², con m=Σg(v)w(v), se obtiene mediante las mismas dos posiciones, sin condicionar por su adyacencia. Se permite que coincidan las muestras, también con las raíces. Las entradas diagonales del grafo son cero. El evento de la raíz sólo multiplica el precio por 0 o 1.

* **MC.** Si todos los cortes enteros cuestan al menos I, entonces i−I≥0. Se redondean las orillas fraccionarias a un corte entero de coste a lo sumo i. El lector comprueba los dominios y los hashes del registro de pisos.
* **HC.** Si β≥b, ρ≤h y h≥8b, para cada ℓ>0 vale i+(h/2−4b)ℓ/2−2b+[(h/2−4b)/(2ℓ)−2b]m²≥0. Se usa el lema físico de compra de mitades del proyecto y la desigualdad |m|≤(ℓ+m²/ℓ)/2. No requiere elegir maximizador, un corte mínimo o un punto extremal.

Una firma no vacía comparte un vecino fijo, por lo que su energía interna se anula. En MC el coste, respecto a cada coordenada no vacía por separado, es afín y alcanza un mínimo en uno de los dos extremos. Basta fijar esos signos y minimizar A z²+2Lz+C en la coordenada vacía. Cuando A>0 y |L|<A el óptimo es −L/A y en los demás casos basta un extremo. Para HC el cuadrado de masa puede introducir una diagonal positiva en una firma no vacía. La misma optimización unidimensional sigue dando una familia física válida. El óptimo sobre todas las cuotas simultáneamente puede ser inferior.

## Comparaciones exhaustivas con los signos binarios

Las cuatro marginales proceden de ficheros NPZ de descubrimiento. Cada peso doble se lee como su fracción diádica exacta, se sustituye por cero si es negativo y se normaliza por la suma positiva. Las huellas de las copias originales se guardan por separado. Precios por umbral y familia en `frc6_portfolio.json`, mínimos en `frc6_binary_minima.json`.

| Instantánea | Evaluaciones estrictamente negativas redondeadas | Tipo que separa frente a todos los signos binarios a 119/5000 | Al mismo efecto a 19/800 |
|---|---:|---:|---:|
| Cuártica oeste | 93 | 23 | 17 |
| Cuártica este | 22 | 17 | 33 |
| Escalón oeste 1 | 22 | 13 | 23 |
| Escalón oeste 2 | 10 | 23 | 23 |

En cada casilla la comparación fija tipo, umbral, techo de densidad y ℓ. Para la cuártica este a 119/5000 y ℓ=1/16, el mínimo sobre 8.388.608 signos binarios del tipo 17 es +1,84176·10⁻⁸ y la política racional alcanza −4,64938·10⁻⁸. La simetría de invertir todos los signos divide el número de casos por dos. Al comparar adicionalmente el tipo 23 en el primer escalón oeste a 119/5000, la enumeración detectó un binario negativo que había escapado al descenso. Su valor es −2,43143·10⁻⁹. La cuota racional obtiene −4,90959·10⁻⁸. El tipo 13 de la tabla aporta allí la separación frente a todos los binarios.

Para certificar los mínimos binarios, la matriz entera K se aproxima por K' = floor(2³⁵K/max|K|), entrada a entrada. Para toda política binaria, el error escalado de su forma cuadrática es menor o igual que n². Por tanto, todos los candidatos al mínimo original aparecen a distancia ≤2n² del mínimo entero aproximado. Se enumeran todas las políticas con aritmética int64 sin desbordamiento y se cotejan todos esos candidatos mediante enteros de precisión arbitraria. Las fracciones finales preservan el signo tras limitar a 256 el denominador de la cuota promovida. El barrido general usa 38 tipos en cuatro marginales, dos umbrales y diez modos. La búsqueda exhaustiva completa de signos para todas las raíces grandes queda fuera de este contrato.

## Verificación y uso

`frc6_rows.row(etiqueta,b,l,h,I)` devuelve la etiqueta, 410 numeradores enteros y un denominador positivo. La etiqueta fija tipo, modo, signo de la firma vacía y signo de las firmas no vacías en orden numérico creciente. Las densidades y los umbrales se suministran como fracciones. Los generadores verifican 0<b, 8b≤l<h≤1/2 y la compatibilidad del piso utilizado por MC. Para HC el parámetro I no figura en la desigualdad.

`frc6_prove.py` compara la contracción de las tablas de Gram y aristas con una cuenta directa sobre cada uno de los 28 subconjuntos de seis vértices de cada tipo de orden 8. El segundo contador reconstruye las biyecciones etiquetadas compatibles y pondera las dos orientaciones de los vértices libres. Ambos denominadores combinatorios son 8! y todos los residuos son cero. Los 147 precios promocionados son negativos exactamente. En MC se hallaron 30 mejoras frente al mejor binario observado pero ninguna de esas mejoras dio una separación en estas instantáneas.

`frc6_controls.py` comprueba cada identidad con residuos cero en C₅, C₇, Petersen, Clebsch, Wagner y Grötzsch, con pesos uniformes y desequilibrados. Se examinaron 4.608 raíces, de las cuales 2.435 tenían repeticiones. La holgura mínima de MC fue cero y la de HC fue 455953/744980000. Se emplearon los parámetros físicos efectivos de cada ejemplo.

`FractionalSix.lean` comprueba el redondeo, la compra física, la identidad de signos y el óptimo interior. `FractionalSixLift.lean` demuestra las desigualdades MC y HC completas como expectativa del indicador de seis raíces por la suma de dos muestras con reemplazo. Ambos módulos se compilaron con Lean 4.21.0 y sus dependencias de axiomas son propext, Classical.choice y Quot.sound. El recuento en los tipos finitos se valida en Python por las dos vías descritas.
