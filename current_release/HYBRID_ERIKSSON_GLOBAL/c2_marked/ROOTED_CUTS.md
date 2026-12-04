# Un corte físico con cuatro raíces y un cuadrado de firmas

Un mismo grafo tiene un piso I para el coste de todos sus cortes. Fijemos cuatro vértices raíz y una partición de las firmas de adyacencia en dos colores. Si g es el signo asignado a cada firma y s su media, el coste interno de este corte es \(i=E[A(v,w)(1+g(v)g(w))]/4\). Condicionada la muestra de raíces, \(i-I\ge0\). Por otro lado, bajo \(\beta\ge b\), la compra proporcional en la orilla mayor y su complemento dan el precio de HC. Para \(P\le H,\ P\ge4b,\ \ell>0\) éste tiene la mayorante
\[
i-2b(1+s^2)+(H-4b)(\ell+s^2/\ell)/2\ge0 .
\]
Cada uno de estos dos precios condicionados se puede multiplicar por el cuadrado de la media de una función arbitraria de una firma. Las cuatro raíces, dos posiciones para el precio y dos para el cuadrado ocupan ocho muestras.

A diferencia de las filas de corte de seis raíces con peso constante, estos precios permiten correlaciones de signo en la función cuyo promedio se eleva al cuadrado. Se prueba el coste mínimo y la compra por separado. Falsación: alternar entre el autovector negativo y el mejor corte para ese autovector en cada tipo de cuatro raíces, y comprobar el precio exacto sobre los primales de 0,0239 que sobreviven en la cola alta. Si no hay separación más allá del corte constante, se abandona esta variante. Si aparece, reproducir independientemente sus columnas enteras y usarla en una reoptimización acotada.
