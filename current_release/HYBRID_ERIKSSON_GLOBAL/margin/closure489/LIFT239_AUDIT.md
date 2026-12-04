# Auditoría del último intervalo de 239/10000

La entrega de 239/10000 utiliza un único localizador importado de dos cálculos bajo la hipótesis β≥19/800. Se comprobaron los signos y la transferencia en el mismo grafo ponderado, se reprodujeron los tres duales completos y se auditó la partición mundial. El alcance del último recuento nuevo es de tres certificados. Para las otras 21 bandas se cotejaron las 410 cotas archivadas de cada productor con las de su verificador y se comprobó su máximo negativo. La cadena de formalización integral desde un grafo hasta las 410 columnas sigue abierta, según el manifiesto.

## El enlace de cuatro a ocho muestras

Fijado un grafo ponderado finito (G,w), sean X₁,…,X₈ iid de ley w. La variable f es una función sólo del tipo libre de triángulos inducido por las cuatro posiciones, incluidas las repeticiones de vértices físicos. En orden de la tabla, los valores sobre vacío, 2K₂, C₄, una arista, P₄, P₃ con un aislado y K₁,₃ son 0,14,7,28,21,11,4. Las siete secuencias de grados distinguen exactamente los siete tipos. Escribamos m=E f, L=16907/1250, U=140059/10000.

Cada auxiliar se descompone en un sumando objetivo de peso uno y una suma de filas de esperanza no negativa. Por tanto L−m≤M₋ y m−U≤M₊, donde M₋ y M₊ son los máximos negativos de sus 410 coeficientes. Así L<m<U, e incluso m pertenece al intervalo cerrado [L−M₋,U+M₊]. Esos dos últimos extremos exactos figuran en el recibo. La lectura de las dos desigualdades no requiere asumir que sus objetivos son filas universalmente válidas. Las dos listas activas contienen un único OB4 y ninguna referencia a LIFT4. [Ámbito y fracciones](lift239_audit.json)

Los dos grupos de cuatro son independientes en este grafo fijo incluso si dos posiciones reciben el mismo vértice. Al multiplicar (f₁−L)(U−f₂) e integrar se obtiene (m−L)(U−m)≥0. La integral opera sobre todos los dibujos de ocho posiciones. Por intercambiabilidad, dentro de un tipo de ocho se promedian las 70 elecciones del primer grupo, con su complemento como segundo. El integrando puede ser negativo en un tipo o asignación concreta. Para una mezcla abstracta de grafos, las variables m serían específicas de cada componente y exigirían el intervalo en cada una. [Prueba de independencia y proyección](AnchorRange239.lean)

El nuevo contador identifica cada cuarteto por grados, promedia sus 70 complementos y reconstruye los 410 precios de las tres filas por separado. Los precios coinciden con el enumerador por órbitas para las 1.230 entradas. Se sustituyeron las tres filas del contador previo por el resultado de este contador. La recomputación de los tres duales completos dio, byte por byte, el SHA de los tres recibos previos. Se usaron el núcleo MIT de Eriksson para los sumandos heredados y los evaluadores físicos del proyecto para el resto. [Contador independiente](lift239_math.py), [replay](lift239_replay.py), [recibos](lift239_recount.json)

Tres comprobaciones físicas directas sobre C₅ con pesos enteros (1,1,1,1,1), (0,2,1,4,3) y (7,2,5,4,1) enumeraron dibujos con reemplazo y probaron exactamente la identidad de producto tras promediar las 70 elecciones del cuarteto. El residuo fue cero en las tres. Estos grafos prueban la identidad incluso cuando m está fuera de [L,U]. En ellos no se presupone que β alcance el umbral.

## Hipótesis físicas y pisos de corte

La banda consumidora es [47597/160000,3/10]. Ambos auxiliares tienen dominio [47597/160000,12077/40000], b₀=19/800, I₀=3947/100000. En el supuesto contradictorio β≥239/10000 se tiene β≥b₀. El piso de la banda es 1/25≥I₀. El multiplicador de LIFT4 es 1202439057421317/625000000000000000000. El máximo recontado en esta banda es −11087039010306761939898332242993241/139191360000000000000000000000000000000000.

* Los cuadrados de Gram son cuadrados de esperanzas de banderas condicionadas sobre sus raíces. Las cuatro clases edgebase, nebase, edgesh y e2 se reconstruyen con los coeficientes y los parámetros del núcleo de Eriksson. El programa comprueba [1,−b₀] en las bases y encuentra los parámetros permitidos cuando e2 está activo, incluida la prueba combinatoria del soporte bipartito. [Auditoría matemática de las reglas externas](../../audit/AUDIT.md)
* Los modos C060, C086all y C086centre usan las compras para las dos vecindades de una arista y su resto. Quiet=0. Si la masa de una vecindad alcanza 1/2, ella sola da una mitad independiente. La fila variance_edge usa las dos compras físicas sobre esa misma arista. cut_R utiliza el piso de **todos los cortes** del grafo y 2/47 sobre el residual, por BCL 1.2(a). [C060](../../../nexus_region4/cycle_060/proof.md), [C086](../../../nexus_region4/cycle_086/proof.md), [transferencia de BCL al residual](ResidueOrient.lean)
* HC y las políticas de dos compras BAL, CUB y RATES sólo emplean β≥b₀ y los extremos de P=ρ/2. En la banda, 0<4b₀≤lo/2<hi/2≤1/4. Las cuotas fraccionarias corresponden a escindir un vértice en gemelos; las compras agregadas vuelven al grafo original. RC4 y FRC4 localizan el coste de un corte físico o la compra sobre cuatro raíces mediante el cuadrado de una media independiente. En la modalidad MC, el piso I₀ se aplica igualmente a los cortes que no minimizan. Para una cuota fraccionaria, un redondeo independiente de los lados tiene por esperanza su coste fraccionario, ya que el grafo no tiene lazos. LG, lower, upper y RHOSOS usan la densidad escalar del mismo grafo y muestras libres para los factores. [Reglas físicas](../../c2_physical/next/RESULTS.md), [cuotas](../../c2_marked/QUOTAS.md), [compras en cuatro raíces](../../c2_marked/FractionalRootedSquare.lean)
* Las optimizaciones sobre cortes para justificar los pisos se toman en el conjunto finito de biparticiones para w fijo. Un corte mínimo cumple la desigualdad por traslado de todo sitio de peso positivo. Los pesos nulos desaparecen en las integrales. No se postuló maximalidad de β sobre los pesos, mínimo soporte, regularidad, ni que las raíces estén en un corte óptimo.

Se reprodujo directamente el segundo verificador con aritmética de fracciones en cuatro dominios. Primero, a 239/10000 y ρ≤3197/10000 se descartaron los costes [0,319/8000] y [319/8000,997/25000]. Después, para ρ≤151/500 se descartó [997/25000,1/25]. Los conteos de rectángulos con contradicción estricta fueron respectivamente 1.127, 1.378 y 5.318. Como control adicional, a 19/800 y ρ≤3197/10000 el cálculo descartó [0,3947/100000] con 1.024 rectángulos. La fuerza de este último piso a 19/800 es independiente de la validez de la transferencia, pues en el consumo ya rige 1/25 a 239/10000. [Derivación de los presupuestos físicos](../../c2_physical/next/cheap_improve/DENSITY_PROOFS.md), [replay](lift239_floor_replay.json)

## Integridad de la entrega

El SHA-256 de FREEZE.json es 2b412fd9c8d902e8087387dbc46cc8916717924883221b93c6cd384329bcffdd. Se comprobaron las 31 dependencias congeladas, los 66 ficheros del manifiesto, los originales de los 22 duales, sus verificaciones y los valores de sus 9.020 cotas de tipo. Las bandas cerradas son contiguas entre 8b=239/1250 y Mantel 1/2. La condición inferior se deduce tomando la mitad w/2, de coste ρ/8. Se usó el piso global 198749/5000000 en doce bandas, el piso 1/25 en tres y 997/25000 en tres. Los techos de densidad de estas seis bandas satisfacen los teoremas correspondientes. Las otras cuatro emplearon carteras sin premisa de piso. [Manifiesto congelado](../../ENTREGA_489/world_239d10000/FREEZE.json), [control de integridad](lift239_audit.json)


## Refinamiento del intervalo para el estadístico de cuatro vértices

Fijados seis dibujos v₁,…,v₆, el evento Aₑ,ₖ pide e aristas entre las seis posiciones y k incidentes con la primera. Incluye dibujos con reemplazo. Sea v₇ una muestra fresca. Si todas las vecindades tienen masa a lo sumo α, se tiene

\[
\mathbb E[\mathbf{1}_{A_{e,k}}(\alpha-\mathbf{1}_{v_1v_7\in E})]
=\mathbb E[\mathbf{1}_{A_{e,k}}(\alpha-D_w(v_1))]\ge0.
\]

El teorema físico del proyecto da α=373/1000 a 19/800 y α=93/250 a 239/10000, pues toda vecindad es independiente. La octava posición queda libre. Para un tipo de ocho, se cuentan 336 elecciones ordenadas de la posición libre, la posición de extensión y la raíz marcada. La localización por 34 eventos de seis posiciones aprovecha la masa de una vecindad aun si el evento inicial fija todas las aristas entre las primeras seis. [Cota de masa independiente](../../c2_marked/ParametricSignature.lean), [lema de esperanza condicional](AnchorMarkedDegree.lean)

| Hipótesis sobre β | Extremo inferior tras el refuerzo | Extremo superior tras el refuerzo | Ganancias adicionales inferior / superior |
|---|---:|---:|---:|
| β≥19/800 | 13,52561483844522 | 14,00582893212016 | 1,2155·10⁻¹⁰ / 5,1734·10⁻¹² |
| β≥239/10000 | 13,52561483844618 | 14,00582893212012 | 1,2251·10⁻¹⁰ / 5,2109·10⁻¹² |

Los valores de la tabla son aproximaciones; la prueba usa los extremos racionales del recibo. Se mantienen los requisitos de densidad y de coste de corte de los dos auxiliares. Las ganancias se miden respecto de sus máximos racionales anteriores al refuerzo, que ya mejoraban los bordes redondeados de LIFT4. El cálculo de descubrimiento usó un LP en doble precisión y redondeó sólo multiplicadores no negativos. La verificación reconstruyó las cuatro sumas para los 410 tipos cada una usando otra enumeración de los sitios. Los controles evaluaron dos pesajes de los seis grafos y recalcularon el precio del evento por multiconjuntos sobre C₅. Si un ejemplo excedía el techo α, se registró su grado máximo verdadero como techo de control. [1.640 precios recalculados y controles](lift239_degree_replay.json), [extremos racionales y 410 coordenadas por suma](lift239_degree_range.json)

El test previo con 24 direcciones de pares independientes de 2K₂ y reemplazo íntegro de los coeficientes cut_R por el piso mayor no produjo una mejora de los máximos con los mismos multiplicadores. Ese resultado sólo describe el ensayo concreto. Los nuevos precios estrecharon el intervalo de m. Esta auditoría no excluyó una banda nueva de β. [Ensayo previo](lift239_improved_range.json)
