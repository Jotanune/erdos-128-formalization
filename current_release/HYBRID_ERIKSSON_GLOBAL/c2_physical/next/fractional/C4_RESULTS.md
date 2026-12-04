# Integración de compras fraccionarias y dos orientaciones simultáneas

La función fractional_cubic_api.row(label,b,lo,hi) reconstruye la columna FCUB a partir del nombre de la política, los extremos de densidad dirigida y el umbral. Devuelve el nombre, 410 numeradores enteros y el denominador positivo común. bank(b,lo,hi) emite las recetas conservadas y pricing(p,b,lo,hi,max_count=65) busca nuevas cuotas en el vector formal proporcionado. El redondeo de descubrimiento a centésimas no reduce el dominio físico del lema de cuotas. El formato FCUB normaliza el máximo común divisor del denominador y las cuotas. Los extremos lo,hi se especifican en densidad dirigida; para la cuenta física se aplica \(P=\rho/2\).

En la instantánea de c4x240 registrada en c4_x240_pricing.json, el catálogo encontró 16 filas con precio negativo y un mínimo de \(-6,7379051\cdot10^{-7}\). En c3w240c obtuvo 34 filas y un mínimo de \(-2,3467278\cdot10^{-6}\). En c4_x240_pricing_FCUB_replay.json quedaron comprobados los 6.560 coeficientes del primer paquete, las cuatro mayorantes de cada receta por subdivisión de Bernstein y su denominador entero. La carpeta principal del maestro actualiza sus primales en el curso de la búsqueda. Cada recibo vincula los valores a la instantánea concreta mediante SHA-256.

## Consulta independiente de columnas

    from verified_columns import verified_column
    values = verified_column(label, b, directed_lower, directed_upper)

El resultado es una lista de 410 Fraction en orden Eriksson. El lector entiende ARMS, BAL, CUB, FCUB y RATES. Los cachés en memoria comienzan con las matrices de adyacencia de los 410 tipos originales. Para cada tipo de raíz enumeramos sus inserciones etiquetadas en subconjuntos de cuatro o cinco vértices. Para las demás posiciones empleamos momentos factoriales. Por ejemplo, con pesos de signo enteros \(x_i/d\) en la cola y \(S=\sum x_i\), los numeradores de las sumas sobre dos y tres posiciones distintas son \(S^2-\sum x_i^2\) y \(S^3-3S\sum x_i^2+2\sum x_i^3\). En una cola de cuatro posiciones se retiran los extremos de la arista antes de contar el término \(P s^2\). Todas las sumas de tipos se normalizan por \(8!\).

audit_partition.py compara cada columna activa de estas cinco familias con el generador de la entrega. Emite además las contribuciones de las filas tras ponderación por los multiplicadores racionales. En p242_partition_five_families.json figuran las dos hojas de \(121/5000\); en ellas coincidieron los 4.920 coeficientes de las doce filas activas. La verificación de las restantes familias y su unión corresponde a la auditoría maestra. En p241_partition_five_families.json figuran las siete hojas de \(241/10000\), sin intervalos pendientes. Se recontaron 16.400 coeficientes de cuarenta filas activas: ocho ARMS, siete BAL, diecinueve CUB y seis RATES. Los 16.400 coincidieron exactamente.

## Ensayo de las dos biparticiones ortogonales del matching

En un \(2K_2\) inducido, orientamos las cuatro clases dobles primero por la incidencia en la primera arista raíz y luego por la incidencia en la segunda. Esto ofrece dos biparticiones distintas del mismo núcleo; cambiamos la fase en cada orientación. Sobre las cinco clases exteriores, incluyendo el antivecindario común, elegimos cualquiera de las \(3^5\) asignaciones en \(\{-1,0,1\}\). Esta cuota exterior se conserva en las dos políticas que comparamos.

Para una política de signo \(g\) del corte fraccionario, \(s=\mathbb E g\), \(P=E(w)\), \(I=E(u)+E(d)\) y \(D=E(u)-E(d)\). La compra física da
\[
 0\le I+aD-aPs+(P-4b)|s|-2b(1+s^2),\qquad |a|\le1 .
\]
Escribamos \(P_0=(L+H)/2\) y \(R=H-4b+|a|(H-L)/2\), suponiendo \(4b\le L\le P\le H\). Entonces
\[
 T_g = I+aD-aP_0s+R\ell/2-2b+(R/(2\ell)-2b)s^2 \ge 0
\]
para \(\ell>0\). Las dos políticas elegidas dependen del mismo matching fijo. \(T_{g_1}T_{g_2}\ge0\), y el producto se representa sobre cuatro sitios nuevos independientes, dos por factor. Dado el matching físico, cada factor se evalúa antes de promediar sobre las cuatro raíces. Esto conserva la correlación que se perdería al multiplicar separadamente las dos medias sobre raíces.

Con cuatro valores de \(\ell\), tres valores de \(a\), dos fases por eje y 243 políticas exteriores, se probaron 139.968 productos por primal a \(3/125\). Todos son estrictamente positivos en las dos instantáneas de orth_c4x240_primal_lower.json y orth_c3w240c_primal_lower.json. Las cotas inferiores racionales superan \(1,68\cdot10^{-7}\) y \(1,49\cdot10^{-7}\), respectivamente. orthogonal_bracket.py computa en enteros todas las parejas y descuenta una cota dirigida del error de cuantización, incluida la masa del suceso raíz. La conclusión descarta para esos dos vectores cualquier combinación no negativa de los 139.968 productos ensayados. Quedan fuera del ensayo las restantes políticas continuas, ociosas o condicionadas por más raíces.


