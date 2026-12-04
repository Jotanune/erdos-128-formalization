# Dos cuartetos independientes en la bifurcación occidental de 477/20000

La auditoría reprodujo los dos duales del intervalo de densidad [5683/20000,1847/6400], su piso 799/20000 y los marcadores exactos de cada rama. La entrega mundial contiene esa bifurcación y otras 31 bandas con una cartera cada una. Se comprobaron los 189 ficheros del manifiesto, los 13.530 precios en los 33 pares de productor y verificador, las fronteras cerradas y el alcance de cada piso. La fuente de cada implicación en el piso tiene umbral a lo sumo 477/20000 y cubre la banda completa. En total, se usan siete valores distintos de piso. El caso 1/25 se usa en [151/500,379/1250] y [379/1250,761/2500]. La primera banda comienza en 19/100 y por ello incluye el extremo requerido 8b=477/2500. La última termina en 1/2. [Cadena por intervalo](b4west_477_chain.json), [manifiesto congelado](../../ENTREGA_489/cases_477d20000/FREEZE.json)

Sea S el evento de que el grafo inducido por cuatro posiciones independientes de un único grafo ponderado finito sea un 2K₂, una arista con dos aislados, o un P₄. Su masa m es un escalar del grafo fijo. Se pone t=2048/4823. En m≥t se usa (m−t)p(C₄) con multiplicador 31686649379189147/10000000000000000000. En m≤t se usa (t−m)p(una arista) con multiplicador 5259897051797777/25000000000000000000. En m=t ambos valen cero. El uso de otro cuarteto, dibujado de modo independiente, da esos productos incluso si la aplicación de posiciones a vértices tiene colisiones. El recuento en un tipo de ocho promedia las 70 elecciones del primer cuarteto. El contador alternativo reconoce las cuatro posiciones por grados. Las dos carteras reproducen los SHA del segundo contador y el máximo de las 410 cotas de cada rama es estrictamente negativo. [Recibo de los dos duales](b4west_exact.json), [contador](b4west_audit.py)

## Una identidad de corte y otra de codegrados

Se escriben p₂ para la probabilidad de 2K₂, p₁ para la de una sola arista y p₄ para la de P₄. Para un par no adyacente u,v, sea Cᵤᵥ el corte entre los vértices que no tocan a u ni a v y su complemento. En cualquier grafo finito simple libre de triángulos, con pesos no negativos de suma uno, se cumple

\[
12\,\mathbb E[\mathbf1_{u\nsim v}\,\mathrm{coste}(C_{uv})]=p_1+p_4.
\]

Para verlo, se dibujan dos posiciones más y se pregunta si son adyacentes y monocromáticas, contando su energía con factor 1/2. Entre los siete grafos de cuatro posiciones, el promedio por las 24 ordenaciones vale 1/12 en la arista única y en P₄, y cero en los otros cinco. Esta afirmación se aplica también a los dibujos en que se repiten vértices. Cuando todo corte cuesta al menos I, resulta \(m-p_2-12I(1-\rho)\ge0\). La parte no negativa depende del grafo fijo. Puede multiplicarse por un segundo precio físico cuya esperanza sea no negativa.

Sean D el grado de un sitio aleatorio y C(u,v) el codegrado de dos sitios aleatorios. Escribamos D₂=E[D²], D₃=E[D³], P=t(P₄) y Q=t(C₄) para densidades de homomorfismos sin prescribir las no aristas. La evaluación en los siete tipos da

\[
m=6\rho-3\rho^2-24D_2+12D_3+36P-18Q,\qquad
p_2/3=\rho^2-4P+2Q.
\]

Defínanse \(G=\mathbb E[(1-A_{uv})(D(u)-C(u,v)-1/6)^2]\) y \(K_z=\mathbb E[D(D-z)^2]\). Ambos son no negativos. Para G, la ausencia de triángulos hace C(u,v)=0 en una arista. Al expandir se obtiene \(G=D_2-D_3-2P+Q-(\rho-2D_2)/3+(1-\rho)/36\). También \(K_z=D_3-2zD_2+z^2\rho\). Para \(z\in\{1/4,7/24,1/3,3/8\}\), sea \(\lambda=72(1-z)/(5-6z)\) y \(d=(18-\lambda)/2\). Se tiene λ≥12 y 0≤d<3. Sustituyendo,

\[
m+d p_2/3+\lambda G+(\lambda-12)K_z
=\lambda/36+[6-13\lambda/36+(\lambda-12)z^2]\rho+(d-3)\rho^2.
\]

El generador maximiza la parábola cóncava sobre la banda cerrada de ρ en cada uno de los cuatro z y selecciona el menor techo. Esta cuenta mantiene el descuento d p₂/3. Para z=1/3 se obtiene en particular la cota sin parámetros \(m+p_2/3\le4/9+2\rho/3-2\rho^2\). [Igualdades y controles independientes](s4p_verify.py), [algebra comprobada por Lean](S4PQuartets.lean)

## API, alcance y precios

La función `s4p_rows.row(clave,b,lo,hi,I)` devuelve la clave, un vector de 410 numeradores enteros y su denominador positivo. El orden de tipos coincide con el de la suite. Admite fracciones de Python o cadenas racionales. `keys()` enumera las 70 combinaciones simétricamente distintas seleccionadas. `floor_at(b,lo,hi)` compone los recibos de piso disponibles por sus dominios y SHA. Un intervalo fuera de 8b≤lo<hi≤1/2, un piso fuera de [0,1/25], una etiqueta inválida o un piso empleado que supere los recibos físicos causa error. La tabla de pisos tiene fecha de esta investigación y se acompaña con sus hashes. [API](s4p_rows.py), [premisas de piso](s4p_floor_sources.json)

En `S4P_X_Y`, S y N son m y 1−m. L es m−12I(1−hi), y LR es la resta exacta m−p₂−12I(1−ρ). U es el techo parabólico uniforme menos m. UT descuenta además d p₂/3. UR usa el valor en la densidad del grafo y descuenta d p₂/3. Los factores `lo`, `hi`, `box` son ρ−lo, hi−ρ y su producto. `sql`, `sqm`, `sqh` son (ρ−t)² con t=lo, el punto medio o hi. El integrando puede tener signo en un tipo de ocho. La esperanza del producto de los dos bloques en el grafo físico vale el producto de sus esperanzas. [Lema Lean 4.21](S4PQuartets.lean), [registro de compilación](S4PQuartets.log)

Se recalcularon 2.439.500 coeficientes con residuo cero. El segundo contador fija una posición en el primer cuarteto y usa las dos orientaciones, clasifica por isomorfismo, reconstruye LR por el coste físico y UR por los cuadrados en vez de leer el vector del productor. Los seis grafos C₅, C₇, Petersen, Clebsch, Grötzsch y Wagner, tanto uniformes como desequilibrados, pasaron los controles usando su auténtico coste de corte mínimo y su densidad. Los primales numéricos se congelaron por hash y se normalizaron como vectores racionales de momentos. Hubo al menos un precio estrictamente negativo en 26 de 29 instantáneas admisibles al recalcular a 19/800, y en 25 de 28 a 119/5000 y a 477/20000. Estas cuentas incluyen instantáneas de intervalos ya cerrados. No son un recuento de regiones nuevas. [Precios por objetivo y banda](s4p_prices.json), [verificación independiente](s4p_verified.json)


## Extensión de las dos ramas

Manteniendo b=477/20000, el piso, las direcciones y los multiplicadores, se reconstruyeron los coeficientes dependientes de la densidad al ensanchar el extremo derecho hasta 1847/6400+1/100000000. El segundo contador volvió a generar las 820 cotas, usando un núcleo distinto para los términos heredados. Los máximos de las dos ramas son, respectivamente, menores que −2,02·10⁻⁸ y −1,18·10⁻⁹. Los ensayos de ensanchamiento en 10⁻⁶ y 10⁻⁴ dejaron precios positivos con dichos multiplicadores. Esta ampliación geométrica queda dentro de la banda mundial ya cubierta por otras carteras. [Prueba de ambas ramas ampliadas](b4west_expanded_replay.json), [ensayos de tamaño](b4west_transfer_search.json)
