# Comprar cada mitad del corte por separado

El certificado global a \(61/2500\) utiliza cinco filas ARMS. El de \(243/10000\) utiliza ocho filas BAL. Reconté sus 5.330 coeficientes sin emplear las matrices del productor. Cada uno coincide con la fracción del catálogo usado por su certificado. La combinación con las demás familias, el techo sobre todos los tipos y el dominio del teorema universal se verifican en el replay maestro de cada entrega.

## Dos mitades físicas

Sea un grafo finito con pesos de suma uno y energía no orientada \(P=\sum_{uv\in E}w_uw_v=\rho/2\). Sea \(U,D\) un corte arbitrario, \(s=w(U)-w(D)\), \(I=e_U+e_D\), \(d=e_U-e_D\). Las mismas cuentas permiten capacidades fraccionarias \(u+v=w\). Supongamos \(\beta\ge b\). Comprando uniformemente \(w/2\) obtenemos \(P\ge4b\).

Si \(s\ge0\), \(f=w|_U/(1+s)\) y \(w-f\) tienen masa \(1/2\). Multiplicando sus energías por \((1+s)^2\) obtenemos, respectivamente,
\[
e_U,\qquad(1+s)e_D-se_U+s(1+s)P .
\]
Cada uno es al menos \(b(1+s)^2\). Definamos \(F=I+(P-4b)|s|-2b(1+s^2)\). Los residuos anteriores multiplicados por dos son exactamente \(F+h(d-sP)\) para \(h=1,-1-2s\). Para \(s<0\), intercambiamos \(U,D\). La interpolación da
\[
           F+h(d-sP)\ge0 \qquad(|h+s|\le1+|s|).
\]
Esto incluye \(s=\pm1,0\). Para \(h=a+ks\), el intervalo de interpolación en todo \([-1,1]\) es equivalente a \(|a|\le1,\ |a|+|1+k|\le2\). La necesidad se obtiene en los tres puntos \(-1,0,1\) y la suficiencia por convexidad en los dos intervalos de signo. Los extremos del polígono son \((-1,0),(0,1),(1,0),(1,-2),(0,-3),(-1,-2)\). El subconjunto \(|a|+|k|\le1\) corresponde a la combinación de signo afín de Eriksson tras reescalar y elegir orientación. Las cinco filas activas ARMS y las ocho BAL emplean pendientes que también admite ese subconjunto. La mejora activa proviene de preservar el contraste y reemplazar la penalización global en cortes de firmas de cinco raíces.

## Convertir la compra en una fila de orden ocho

Fijadas cinco muestras raíz independientes del grafo y su adyacencia inducida, la orientación de cada vértice nuevo depende de sus cinco firmas binarias. La matriz sobre 410 tipos resulta de promediar el indicador de la raíz por el funcional puntual. Las raíces y la cola se muestrean iid con reemplazo en el grafo físico. Condicionado el tipo abstracto de las ocho posiciones, se promedia sobre las \(8!\) etiquetas. El muestreo con reemplazo permite que varias posiciones representen el mismo vértice original.

En la familia ARMS se usa \(|s|\le \ell/2+s^2/(2\ell)\), con \(\ell>0\). Con cuatro raíces quedan cuatro sitios y el monomio \(Ps^2\) se mide directamente. Con cinco, se sustituye su coeficiente \((1/(2\ell)-k)P\) por un techo, tomando \(H\) si el coeficiente es no negativo y \(4b\) si es negativo. Para \(P\le H\), todas las filas resultan de una desigualdad puntual. En las cinco activas, \(1/(2\ell)-k>0\).

En la familia BAL, para \(L\le P\le H\), elegimos \(C=(H-4b)/(2\ell)-kH\) y exigimos \(C+kr>0\) en \(r=L,H\). Sea \(A_r=(r-4b)^2/[4(C+kr)]\), y \(A(P)\) su interpolación afín entre \(L,H\). Completando el cuadrado en cada extremo y usando que ambas expresiones son afines en \(P\),
\[
   (P-4b)|s|-kPs^2 \le A(P)+Cs^2 .
\]
La fila resultante es \(I+a d+k s d-a sP + A(P)+(C-2b)s^2-2b\ge0\). Requiere tres sitios libres. Los dos replays usan \(L=1243/10000,\ H=3197/20000\) en energía no orientada. Las pruebas físicas de las filas únicamente suponen \(b\le\beta,\ L\le P\le H\), según la familia. La justificación de esta banda para el contraejemplo universal forma parte de la reducción maestra, que también recibe la restricción del coste mínimo del corte. No intervienen las guardas B03/B08/B09 en estas dos construcciones.

## Verificaciones

| Umbral | Filas activas | Coeficientes comparados | Máxima diferencia | Recibo |
|---|---:|---:|---:|---|
| \(61/2500\) | 5 ARMS | 2.050 | 0 | c3w_independent_columns.json |
| \(243/10000\) | 8 BAL | 3.280 | 0 | c3w243_independent_columns.json |

El verificador audit_rows.py lee el enumerador de grafos de Eriksson. Enumera subconjuntos de raíces y sus isomorfismos con el representante etiquetado. En la cola suma momentos factoriales sobre aristas no orientadas. El generador principal enumera permutaciones de ocho posiciones y construye tensores de pares de firmas. Los dos algoritmos coinciden entrada por entrada, comprobando también el denominador usado por el replay maestro. Las recetas racionales activas en cada archivo están vinculadas por SHA-256 a su certificado dual.

En physical_gate.py recorrimos todos los 138.048 cortes orientados de doce grafos ponderados: C5, C7, Petersen, Clebsch, Wagner y Grötzsch, cada uno con pesos uniformes y con pesos enteros desiguales normalizados. Calculamos la \(\beta\) real de cada ejemplar enumerando los vértices del politopo de mitades. La transferencia de masa entre dos cuotas fraccionarias en un grafo sin lazos da una función cóncava sobre la recta, así que hay un óptimo con a lo sumo una cuota fraccionaria. Se verificaron los seis vértices del polígono y su centro, las 13 mayorantes activas y sus diferencias respecto de la compra. Todas las holguras fueron no negativas. En cada grafo con \(P\) fuera de la banda de publicación, el recibo consigna la ampliación usada y la \(\beta\) real. Ningún ejemplo certifica por sí solo un umbral universal.

TwoArms.lean construye las mitades para un grafo con los tipos de la suite congelada, comprueba los precios, la interpolación afín, la mayorante ARMS de coeficiente positivo, los cuadrados y la interpolación de densidades BAL. El recuento finito que enlaza estos polinomios con los 410 tipos está auditado separadamente en Python racional. No se afirma una formalización Lean del programa de recuento ni del certificado mundial íntegro. El recibo twoarms_lean_receipt.json registra compilador, hashes y axiomas usados.

## Tercer mecanismo y ensayo a 3/125

Una quinta raíz permite medir \(s^3\) mediante el producto de los tres signos libres. En la mayorante anterior añadimos \(J s^3 + D(P)s\), con \(J\) fijo y \(D\) afín en \(P\). Para \(r=L,H\), \(B_r=C+kr>0\), \(|J|\le B_r/3\), el coeficiente \(A_r\) mayora
\[
  \max_{g\in\{-1,1\},\,0\le t\le1} \big[(r-4b-gD_r)t-B_r t^2-gJt^3\big].
\]
El polinomio es cóncavo en el intervalo. Una tangente en una abscisa racional delimitando el máximo, seguida de redondeo hacia arriba, produce una cota certificada. La interpolación en densidad conserva el sentido. La señal cúbica puede cambiar el precio aun manteniendo la misma firma, el mismo \(k\) y la misma curvatura.

El vector formal conservado en c3w240_sample_primal.npz tiene SHA-256 6590bc5986dd632f074b96a3b45d082d4d9cb011e28785348638e38b35222b47. La mejor de 37 filas cúbicas que lo separan a \(b=3/125\) da
\[
 -15142505992535334791123771376671/22034266861164660612264903750000000000.
\]
El mismo corte con la mayorante cuadrática daba aproximadamente \(+4,58746\cdot10^{-8}\). audit_cubic.py certifica por coeficientes de Bernstein en intervalos racionales los dos signos y ambos extremos de densidad de las tres mejores recetas. Recuenta 1.230 coeficientes y verifica las tres separaciones en aritmética exacta contra los pesos diádicos normalizados. El mayor grado de subdivisión de la primera receta fue 18. El estado universal de \(3/125\) depende del maestro y del tratamiento de los bordes de sus hipótesis.

## Antecedentes y reproducción

La construcción parte de los dos medios físicos complementarios, el diamante asimétrico y los tipos de Lluis Eriksson. Se reutiliza su enumerador mediante importación desde la copia de referencia con su licencia MIT. Los generadores, el recuento alternativo y los lemas de esta carpeta son específicos del híbrido. [Repositorio de Eriksson, revisión de referencia](https://github.com/lluiseriksson/erdos128-matching-intersection/tree/b4e09ef25b7f0998e0ae1c01c39f795f07902fdb).

Desde este directorio, con el intérprete del proyecto y la opción -B:

    python -B audit_rows.py c3w 61/2500 1243/10000 3197/20000
    python -B audit_rows.py c3w243 243/10000 1243/10000 3197/20000
    python -B physical_gate.py
    python -B audit_cubic.py c3w240_sample 3/125
    python -B hc_compile.py

