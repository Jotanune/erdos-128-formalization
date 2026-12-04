# Exclusión racional del residual de 489/20000

Se excluye la ley de ocho muestras de todo grafo ponderado finito libre de triángulos del residual con β≥489/20000. El [dual](fullH_dual.json) reúne 402 sumandos, incluidos 337 cuadrados de banderas ordinarios y 36 compras sobre cortes de seis raíces. La [comprobación racional](fullH_receipt.json) da 410/410 coeficientes negativos, con máximo −3,997810751842103·10⁻⁶ en el tipo 27. Un ensayo intermedio ya excluía toda la subbanda [159/500,3197/10000], con máximo −5,957198245981375·10⁻⁷. [Subbanda](upper_receipt.json).

**Hipótesis del residual.** Se usa 151/500≤ρ≤3197/10000, i>411/10000 y i+(3/20)(P−151/1000)>2/47, con P=ρ/2 e i la menor energía monocromática entre los cortes físicos del grafo. En el programa se probaron más restricciones. En este dual no se usó ninguna reponderación BCL, cota de grado máximo, suelo de maximizador, cota de varianza global, proyección escalar sobre Q, suposición de regularidad ni identificación de órdenes de distintos grafos. La única fila escalar de densidad que queda activa es `density_lo_5`; la cota superior de densidad se usa además en la compra y en los coeficientes bipartitos regionales. Las reducciones B03, B05, B07, B08 y B09 ponen un contraejemplo en este dominio; su alcance sobre todos los cortes mínimos se verifica en la entrega integradora. La demostración del residual en sí no depende de la lista de 3.208 hojas.

## Descuentos de dos vecindades

Sea uv una arista orientada. A=N(u) y B=N(v) son independientes disjuntos, con masas a,b. Sean R su complemento de masa r, c la energía entre A y B y e_R la energía de R. Las aristas cuentan una vez. Si una vecindad pesa al menos media unidad, hay una mitad independiente. Por tanto basta considerar a,b<1/2 y r>0. Orientando la arista para que a≥b, tomamos s=(1/2−a)/r y h=(a−b)/r. Una compra centrada en R de cuota sr ahorra G respecto de s²e_R. La elección entre A con esa compra y B con su complementaria, con probabilidades 1−s y s respectivamente, da 4β≤(1−h²)(P−c)−4G. En particular P−c≥4β y, como r≤1, P−c−4β≥4β(a−b)². Esto justifica los tres cuadrados de `variance_edge` activos.

Un brazo centrado de cuota t y precio esperado a lo sumo t²(A₀ e+B₀) en unidades normalizadas, con e=e_R/r², se contrae hacia la compra proporcional manteniendo la cuota. La ganancia en 4G/r² es al menos mín(1−h,(1+h)t/(1−t))² [(1−A₀)e−B₀]. Además P−c≥e_R. El árbol racional cubre e∈[0,1/4], h∈[0,1] y demuestra que la mejor ganancia más h²e es ≥me−n. Así **P−c−m e_R+n r²−4β≥0** puntualmente en cada arista. Los parámetros activos son (89/250,3557/100000) de C060, (317/1000,331/12500) y (681/1000,3987/50000) de C086. Las dos últimas rectas llevan `quiet=0`; sus nombres históricos ‘all’ y ‘centre’ identifican los parámetros, y sólo la proyección escalar posterior del artículo requiere las ventanas de esos nombres. No se usa la proyección. Los descuentos de C086 emplean las compras centradas de C084 con la constante cúbica 8/27 y las particiones físicas recibidas. [C060](../../nexus_region4/cycle_060/proof.md) · [C084](../../nexus_region4/cycle_084/proof.md) · [C086](../../nexus_region4/cycle_086/proof.md).

Para `cut_R`, ponemos A y B en colores opuestos. Tomamos una bipartición óptima de R y elegimos su orientación por moneda justa. La energía monocromática esperada es i(R)+(P−c−e_R)/2. Por BCL, teorema 2(a), en R arbitrario se tiene i(R)≤(2/47)r² por transferencia a los pesos. Se deduce **P−c−e_R+(4/47)r²−2i≥0**. El dual utiliza la versión con 411/10000 y la versión inclinada de B09. Se exige únicamente el teorema universal 2(a) sobre R. [Balogh, Clemen y Lidický](https://arxiv.org/abs/2103.14179).

Todos estos márgenes puntuales se multiplican por el cuadrado de una combinación lineal de las diez banderas sobre una arista en cuatro sitios, usando muestras condicionalmente independientes fuera de los dos anclajes. En ocho sitios se obtiene la tabla de 100 productos. El recuento no presupone independencia después de condicionar por aristas entre las muestras de distintos bloques.

## Corte y mitad sobre seis raíces

Para una asignación de signos a las firmas de seis raíces, sean e_A,e_B las energías de las dos partes, c su cruce y h la diferencia de masas en valor absoluto. Sea B el lado mayor y q=h/(1+h). Las dos mitades físicas A+q B y (1−q)B dan

$$
 (1+h)^2 β ≤ (1+h)^2 e_A+h(1+h)c+h²e_B,\qquad
 (1+h)^2 β ≤ e_B.
$$

Multiplicando la segunda por 1+2h, sumando y dividiendo por 1+h resulta 2β(1+h)²≤i_S+hP, con i_S=e_A+e_B. Si β≥T, P≤P̄ y M=P̄−4T≥0, para cualquier λ>0 se sigue de 2λh≤λ²+h² que

$$
 i_S - 2T + M λ/2 + \big(M/(2λ)-2T\big) h² \ge 0.
$$

El cuadrado del desequilibrio y la energía monocromática usan sólo dos muestras adicionales. Tras condicionar por el patrón de las seis raíces, se promedian asignaciones fijas de signos; el lado mayor puede cambiar porque la desigualdad final es simétrica. En caso de empates h=0 se usan las propias dos partes. Además todo corte obtenido por firmas tiene i_S≥i. Tres asignaciones concretas usan esta última desigualdad con el suelo de B09.

## Controles y alcance

El primer falsador separó los archivos anteriores con las matrices C060/C086 y las asignaciones discretas de signos. La compra HC separó el primal EG en 216 elecciones registradas. El nuevo dual completo pasó en la tercera optimización. El segundo contador fija el par libre no ordenado y clasifica el complemento por isomorfismos. Reprodujo 11.836.700 entradas de masa, 11.836.700 entradas de aristas y 287.000 primitivas de dos raíces con residuo exactamente cero. [Recuento independiente](independent_tables.json).

Los controles físicos recalculan β e i exactos en C₅, C₇, Wagner, Petersen, Clebsch y Grötzsch, cada uno con pesos uniformes y con pesos enteros desequilibrados normalizados. Se verificaron los márgenes de los tres descuentos, la mejora en varianza de arista y el corte residual con el valor físico real de i en 198 aristas. La réplica de C060 verifica 28 y 158 hojas; C084 comprueba 23.797 nodos racionales; C086 verifica 713 nodos. [Recibo físico y dependencias](physical_gate.json).

`python -B replay.py fullH` comprueba los 410 signos. `python -B independent_tables.py` contrasta las tablas. `python -B physical_gate.py` comprueba las instancias físicas y las dependencias de compra. El código de investigación y las fuentes consultadas están identificados en el paquete. Las cuatro pasadas de optimización son un presupuesto experimental; las multiplicaciones enteras y los signos prueban el resultado final.
