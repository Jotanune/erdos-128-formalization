# Auditoría de cuotas fraccionarias en orden ocho

**La reserva continua separa dos adversarios que admiten las \(2^{20}\) políticas binarias de cada funcional ensayado.** En el primal final c3w240c la mejor compra cúbica encontrada usa una sola cuota interior. Las otras diecinueve están en los extremos.

| Distribución formal | Familia, raíz | Menor precio binario de ese funcional | Precio fraccionario certificado |
|---|---|---:|---:|
| c3w240 | BAL, tipo 7 de cinco raíces | \(+3,6940\cdot10^{-8}\) | \(-2,0293\cdot10^{-6}\) |
| c3w240c | Cúbica, mismo tipo | \(+1,19969\cdot10^{-8}\) | \(-2,34673\cdot10^{-6}\) |

La primera comparación usa el mínimo binario exhaustivo archivado por el integrador. Para la segunda, audit_best_cubic.py calculó la tabla completa por transformada de Walsh–Hadamard sobre enteros, y volvió a evaluar la firma minimizadora recuento por recuento. La ventaja se refiere a los parámetros concretos del funcional y a cada distribución especificada. El certificado de una cota universal requiere además excluir los demás vectores formales admisibles.

## Validez sobre el grafo original

Sea \(w\) un peso de probabilidad en un grafo finito y \(g(v)\in[-1,1]\) una función de la firma de \(v\) respecto de cualquier muestra marcada de raíces. En cada muestra fija, definimos dos submedidas \(u(v)=(1+g(v))w(v)/2,\ d(v)=(1-g(v))w(v)/2\). Son no negativas y \(u+d=w\). Su desequilibrio firmado es \(s=\sum_v w(v)g(v)\). Si \(s\ge0\), \(f=u/(1+s)\) y \(w-f\) son mitades físicas. Si \(s<0\), se intercambian las dos submedidas. El argumento de dos compras separadas opera sobre el mismo grafo, conserva sus capacidades y permite \(g(v)=\pm1,0\) o cualquier cuota interior. El mínimo del corte que pudiera intervenir en la reducción exterior se sigue evaluando en ese mismo grafo.

Con \(P=E(w), I=E(u)+E(d), D=E(u)-E(d)\), se obtiene, bajo \(\beta\ge b\),
\[
 I+(P-4b)|s|-2b(1+s^2)+(a+ks)(D-sP)\ge0
\]
para \(|a|\le1,\ |a|+|1+k|\le2\). Las mayorantes BAL y cúbica se aplican sin otro cambio en \(L\le P\le H\). En una muestra iid con vértices repetidos, los productos de cuotas se calculan multiplicando sus valores, incluso cuando las firmas coinciden. Dos posiciones nuevas son independientes bajo el muestreo condicionado a las raíces físicas. El funcional cúbico usa \(s^3=\mathbb E[g_1g_2g_3]\). Sustituir \(g^2=1\) para una misma firma interior borraría el efecto medido.

FractionalArms.lean construye ambas submedidas, sus masas y su suma e instancia el lema físico ya compilado. El recibo registra Lean 4.21.0, 14,8 s y los axiomas estándar propext, Classical.choice y Quot.sound.

## Recuentos y pruebas adversarias

Para la primera fila, \((a,k)=(-1,0)\), \(\ell=1/8\), \(b=3/125\), \(L=1243/10000,H=3197/20000\). La quinta firma tiene \(g=-41/100\). La enumeración independiente de audit_fraction.py forma subconjuntos de cinco raíces del huésped, etiqueta las raíces y recorre los seis órdenes de la cola de tres sitios. Los 410 elementos de su vector racional están en fractional_410.json. compare_archive.py comparó todos contra las primitivas y el productor originales, con residuo máximo cero. Los pesos archivados producen exactamente
\[
 -192742730215868945882212249873/94979776478336438811239376000000000.
\]

Con la cúbica, el mejor precio encontrado conserva \((a,k,\ell)\), toma \(J/\min(C+kL,C+kH)=1/3\), y cambia la entrada interior a \(-36/100\). Se ensayaron 57 inicializaciones o elecciones de parámetros sobre cinco raíces, con 40 registros de separación. El precio exacto es
\[
 -28204596025767177139413245577269/12018691015180728105453187500000000000 .
\]
El mínimo sobre todas las firmas binarias para los mismos parámetros es
\[
 226579654843919635349308853263/18886514452426858451426437500000000000.
\]
El cálculo independiente verificó las 410 entradas de la fila fraccionaria, las 410 entradas del minimizador binario y las cuatro mayorantes cúbicas por subdivisión de Bernstein. El SHA-256 del primal es 37c36ae83319d5d53836587d71900f84cb7c15a33a32ca1b5b2aa465997a75ae.

Para cada familia se comprobaron 13.660 sucesos de raíces ordenadas en C5, C7, Petersen, Clebsch, Wagner y Grötzsch, cada uno con pesos uniformes y con pesos enteros desiguales normalizados. Se verificaron 3.200 políticas con alguna cuota efectivamente interior, junto con un control interior explícito por ejemplar. En las doce instancias se calculó la \(\beta\) real, se verificaron directamente ambas mitades y sus energías, y se ensanchó la banda de energía cuando el grafo lo requería. Los detalles de cada caso se conservan en fractional_physical.json y fractional_cubic_physical.json.

Para el \(2K_2\) etiquetado de cuatro raíces y sus nueve firmas, 35 elecciones distintas del funcional ARMS de cuatro colas, con cinco valores de \(\ell\) y siete pendientes, dieron cero nuevas separaciones fraccionarias en c3w240c frente al mejor signo binario. En cada caso se enumeraron los 512 signos. La búsqueda continua fue local y no demuestra una barrera de las cuotas fraccionarias en esta familia.

## Reproducción

Desde este directorio, con el intérprete Python del proyecto:

    python -B audit_fraction.py
    python -B compare_archive.py
    python -B physical_fraction.py
    python -B search_quota.py
    python -B audit_best_cubic.py
    python -B physical_fraction.py --cubic
    python -B hc_compile.py

