# Revisión de la cota estricta 23/1000

[English version](REVIEW.md)

**Dictamen del 12 de diciembre de 2026.** El teorema integrado en `Bound23.Final` tiene el alcance anunciado. Todo grafo finito simple sin triángulos, con pesos reales no negativos de suma uno, admite una mitad física de energía estrictamente inferior a $23/1000$. La firma final carece de hipótesis de validez de filas o certificados y de supuestos externos sobre particiones o realizabilidad. Parte de las comprobaciones finitas utiliza evaluación compilada. La conjetura de constante $1/50$ sigue abierta.

Se trata de un control cruzado interno. Revisé de manera independiente la deducción final, los términos de Gram y las tres regiones de las desigualdades de cuota. Escribí lectores aritméticos separados de los generadores. En las demás familias de precios comprobé los datos de entrada, su aritmética y el enlace con la contradicción. La revisión de la selección de masa fija y de las proyecciones de orden superior se encargó a terceros dentro del proyecto, debido a mi participación en su desarrollo. La deducción a partir del grafo requiere justificación además de la comprobación de las cuentas. Esta revisión carece de carácter de evaluación por pares externa.

## Reconstrucción del argumento

La energía de `Erdos128.Definitions` divide por dos la suma ordenada de adyacencias. Cada arista cuenta una vez. La caja compacta $0\leq f\leq w$, cortada por el hiperplano cerrado de masa $1/2$, contiene $w/2$. La continuidad de la energía da el mínimo de `Bound23.Minimum` también para capacidades nulas. El teorema `original` produce la propia ocupación sin pedir un minimizador.

Si toda mitad costara al menos $T=23/1000$, tendríamos $\rho=2E(w)\geq8T$ al considerar $w/2$. La desigualdad ponderada de Mantel da $\rho\leq1/2$. Por tanto basta cubrir $[23/125,1/2]$. En la tabla todos los extremos se incluyen y se cotejaron con aritmética racional. El soporte fija la variable de Bernstein, mientras que el intervalo activo delimita la aplicación de la desigualdad estricta. Confundirlos cambiaría varios certificados.

| Programa | Intervalo activo | Soporte | Pendiente | Términos | Margen mínimo tras el desplazamiento, en unidades de $10^{-30}$ |
|---|---|---|---:|---:|---:|
| A | $[23/125,2617/10000]$ | $[23/125,59/200]$ | −1 | 3.689 | 5068812992203249755495335 |
| B | $[2617/10000,59/200]$ | igual | 0 | 3.531 | 49369467845148332737073 |
| C | $[59/200,157107/500000]$ | igual | 0 | 340 | 271726434755294356785217490 |
| D | $[157107/500000,15763/50000]$ | $[59/200,15763/50000]$ | 1 | 2.069 | 920742420988389918447604 |
| E | $[15763/50000,3197/10000]$ | $[59/200,3197/10000]$ | 1 | 1.745 | 2261292016828215609641290 |
| F | $[3197/10000,1/2]$ | igual | 0 | 1.634 | 8318074213990244907076596973 |

En el soporte $[l,u]$ se multiplican los pesos de Bernstein de parámetro $(\rho-l)/(u-l)$ por la distribución de los grafos inducidos en ocho posiciones independientes muestreadas con reemplazo. La masa sigue siendo uno en los extremos y en grafos de menos de ocho vértices. La cobertura de tipos se aplica a realizaciones libres de triángulos. Las permutaciones actúan sobre posiciones y admiten que coincidan los vértices muestreados. En ningún momento se divide por la probabilidad de una configuración concreta.

Para cada grafo y cada nodo, la suma de las contribuciones con signo, redondeadas **hacia arriba**, queda estrictamente por debajo de $10^{30}\min(a\rho)$, donde $a$ es la pendiente y el mínimo se toma en el intervalo activo. Al promediar y deshacer la escala resulta la desigualdad estricta de `Lanes.signed_sum`. Por otro lado, `Accord.Main` da la cota inferior conjunta $a\rho$ para los tres objetivos, las 1.078 restricciones auxiliares y los 304 enlaces. El argumento conjunto importa, pues un objetivo y 133 enlaces tienen multiplicador negativo. `Even.Result` establece la no negatividad de la suma de los 672 términos de Gram. Los 10.951 términos restantes proceden de las desigualdades del grafo, aplicadas al soporte adecuado bajo el supuesto de que ninguna mitad sea barata. La comprobación complementaria `Price.once` certifica que exactamente uno de los diez selectores recoge cada uno de estos términos y ninguno selecciona una fila de otro grupo.

La contradicción se formaliza en `Lanes.split_bill` y `Lanes.contradiction`. Con `Balance.partitions` se demuestran las desigualdades de dos y tres clases usadas en el lema de selección, y `Projection.prices` suministra la última familia de precios. Estas desigualdades de partición tienen como antecedente el trabajo de Balogh, Clemen y Lidický citado en los artículos. La derivación formal las obtiene dentro de la biblioteca. El teorema independiente `outside` combina los programas primero y último con los límites de densidad, incluidos $2617/10000$ y $3197/10000$.

En un grafo sin pesos de orden positivo $n$ se multiplica la ocupación por $n$. Entre dos posiciones parciales se desplaza masa hacia una de menor grado ponderado actual. El resto cuadrático es negativo si hay adyacencia y nulo en otro caso, de modo que la energía no crece. En cada paso se satura o vacía al menos una posición. Al quedar como máximo una posición parcial hay $\lfloor n/2\rfloor$ completas. Retirar el resto no aumenta la energía. `Universal.Integral` la identifica con el número de aristas inducidas. Se deduce $1000e(S)<23n^2$ para $n>0$. El grafo vacío se cubre en la versión débil, puesto que la estricta sería falsa.

## Comprobaciones exactas

`check_ceilings.py` lee los registros comprimidos de los seis programas, el índice de precios, las entradas de Lean, los subtotales de bloque y los paneles con signo. Para la coordenada $v$ y el multiplicador $n/d$ se obtiene por división euclídea el único entero $c$ que verifica

$$(c-1)d<10^{30}nv\leq cd,\qquad d>0.$$

El recálculo prescinde del empaquetado aritmético de Lean. Coincidieron las 13.626.760 coordenadas y las 5.740 entradas de panel. En 6.216.782 de las coordenadas el cociente era entero antes del redondeo. La tabla da los márgenes de separación. Una posible mejora uniforme de la cota sobre mitades exigiría un argumento adicional.

`check_gram.py` contrasta 48 tipos en 14 ordenadas. Para las 1.372.952 entradas matriciales se efectuaron 133.664.468 productos enteros. Fijada la sucesión de raíces, las dos alas son muestras independientes de la misma ley. El factor de Gram aporta así una suma de cuadrados de medias condicionales. Para el cómputo por grafo se ordenan las raíces y se dividen las posiciones restantes en dos alas iguales. Se fija en una de ellas la primera posición libre, se duplica por la simetría comprobada de la matriz y se restituyen las ordenaciones interiores. Por separado se cotejaron las 40.320 permutaciones y sus inversas. Coincidieron las 275.520 identidades individuales y las 5.740 entradas agregadas.

`check_quotas.py` comprueba máscaras de raíces, capacidades, vecindades comunes, pesos exactos y testigos de factorización en los tres casos. Reconstruye los polinomios por productos escalares de columnas. Se distinguen 160 certificados con cuatro raíces y 66 con cinco, estos últimos usados 102 veces en proyecciones de orden superior. Coincidieron las 678 identidades regionales y las 226 envolventes. Intervienen 86.281 filas de factores, 1.356 bloques pareados y 72.421 monomios testigo. Al enumerar directamente cuatro posiciones ordenadas de raíces y dos pares ordenados se recuperaron las 194.340 coordenadas de precios con signo. La simetría de cada par explica el factor cuatro. Se verificaron aparte 18.860 coordenadas correspondientes a 23 restricciones afines.

Para pasar al grafo, sean $P,U$ las ocupaciones inicial y disponible, $h=1/2-\sum P$ y $m=\sum U$. Los casos son $h\leq0$, $0<h<m$ y $h>0$ con $m\leq h$. Sólo el segundo precisa dividir, con $x=h/m$. Las dos partes independientes de $P$ se obtienen mediante las raíces que tienen en común los sitios de ocupación positiva. Cada masa independiente es estrictamente inferior a $1/2$ bajo el supuesto de contraejemplo y los denominadores de retención son positivos. En la región intermedia se ensaya $P+xU$ y, para el soporte central, se selecciona masa de $U$ o se retira de $P+U$. Estos dos últimos costes llevan el factor $16/27$ en energía duplicada. La sustitución $mx=h$ sólo se hace en la región intermedia. Los momentos con signo usan $|h|\leq1/2$ y $|q|\leq1$. Las medias de las funciones de cada par contienen el factor $2\,\mathrm{gap}\,d^2$, donde $d$ es el denominador del perfil. Por independencia se eleva al cuadrado y queda un multiplicador no negativo. En el intervalo central acortado aparecen dos cambios de coordenadas distintos, de razón $9607/12350$ para los certificados de cuatro raíces y de razón $9607/10130$ para las restricciones de filas de D.

`check_controls.py` prueba 13 alteraciones en memoria de los datos originales. Entre ellas hay cambios de signo, denominador, redondeo, permutación inversa, coeficiente de Gram, factor matricial, capacidad y envolvente. Todas se rechazaron. Son controles de diagnóstico.

## Confianza y reproducción

Las dos raíces son `Bound23.Final` y `Bound23.Outside`. `check_closure.py` sigue las importaciones hasta las bibliotecas fijadas y contrasta huellas de entradas, fuentes y objetos, dependencias, versión, salidas, límites y axiomas. `closure.json` conserva literalmente las firmas y los informes finales de axiomas. La compilación revisada utiliza Lean 4.21.0, revisión `6741444a63ee`, y Mathlib v4.21.0. Incluye 2.878 módulos locales y 3.158 ficheros de datos. Hubo 28 avisos de estilo o deprecación en 17 módulos. Todos se compilaron dentro del límite de un hilo.

Sólo figuran `propext`, `Classical.choice`, `Quot.sound` y `Lean.ofReduceBool`. Este último interviene en todos los resultados finales y amplía la base de confianza al compilador y la ejecución de los controles finitos. Se registraron 1.751 usos de `native_decide` en 1.528 ficheros. De los 3.580 informes de axiomas, 2.091 incluyen esta dependencia. Un mismo teorema puede dar lugar a numerosos controles e informes. Las huellas identifican la compilación revisada. Para reproducir las demostraciones hay que volver a compilar.

Desde el directorio de esta revisión se pueden ejecutar las siguientes órdenes con Python 3.12 y su biblioteca estándar tras extraer los paquetes de la prueba universal y del suplemento racional y compilar ambas raíces. `SRC` apunta a la carpeta Lean con `Bound23/`, `Even/` y `data/`. `SUPP` contiene `prices.json.gz` y `terms/summands.json`. `BUILD` contiene `obj/` y `receipts/`. Los lectores admiten rutas absolutas y relativas. La carpeta de repetición preserva los recibos de referencia.

```sh
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
sha256sum -c SHA256SUMS
mkdir -p rerun
for k in ceilings gram quotas controls; do
  python -I -S -B "check_$k.py" --source "$SRC" --supplement "$SUPP" --output "rerun/$k.json"
  cmp "$k.json" "rerun/$k.json"
done
python -I -S -B check_closure.py --source "$SRC" --build "$BUILD" --output rerun/closure.json
cmp closure.json rerun/closure.json
```

Si difiere una huella de objeto, conviene investigarlo comparando con las versiones fijadas y la reconstrucción limpia. Los lectores reconocen la disposición de estas fuentes concretas.
