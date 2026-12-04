# La combinación positiva sobre muestras del original

**Teorema 36.1.** Todo grafo finito ponderado sin triángulos con densidad orientada \(r\le383/2000=0{,}1915\) satisface \(\beta\le1/50\). La afirmación también vale para graphons sin triángulos. Los grados pueden variar libremente. La nueva parte empieza en \(761/4000\), extremo del teorema 23.1.

**Distribución de referencia.** Muestrear siete sitios con reemplazamiento según \(w\). El grafo sobre las siete posiciones es simple y sin triángulos; dos posiciones coincidentes son no adyacentes. Para cada uno de los 107 tipos no etiquetados \(G\) de orden siete sea \(p_G\) su probabilidad. Dado el tipo, todas sus etiquetaciones son equiprobables por intercambiabilidad. Una expresión que se evalúa en siete posiciones tiene por esperanza \(\sum_G p_G a_G/7!\), donde \(a_G\) suma la expresión sobre todas las permutaciones de un representante. El factor común \(7!\) se conserva en los verificadores.

**Filas de momentos.** Fijar el tipo etiquetado \(H\) de las primeras \(k\) posiciones. A un sitio adicional le corresponde su máscara. A un par de sitios adicionales le corresponde la pareja no ordenada de sus máscaras y la indicatriz de su arista. Dados valores enteros \(v_i\) para los posibles patrones de un sitio o de un par, marcar dos extensiones del mismo tamaño en posiciones nuevas y disjuntas. Entonces
\[
 \mathbb E\big[\mathbf1_H\,v(\text{primera extensión})v(\text{segunda extensión})\big]
 =\mathbb E\big[\mathbf1_H\,\mathbb E(v\mid\text{sitios raíz})^2\big]\ge0 .
\]
Las raíces son las mismas en ambos factores. Las dos extensiones son condicionalmente independientes dadas sus identidades; se permiten repeticiones en el original. En el recuento sobre un tipo \(G\) de siete posiciones se utilizan posiciones distintas. Confundir esas dos operaciones alteraría la matriz de momentos. Los tipos J y D del certificado usan respectivamente extensiones de uno y dos sitios. Los dos signos de la identidad de densidad de 35.1 se codifican como d+ y d-. Las filas C son los cortes marcados de 35.1. Para las tres cajas del certificado principal bastan estas cuatro clases de desigualdades, contando los dos signos como una identidad.

**Certificado exacto.** dual_cortes_siete.json guarda los siguientes intervalos cerrados consecutivos y un multiplicador entero positivo para cada fila. En cada intervalo los coeficientes se mantienen fijos en todos los grafos y todas las densidades.
\[
\begin{array}{c|c|c}
\text{extremo izquierdo}&\text{extremo derecho}&\text{filas con peso positivo}\\\hline
761/4000&1527/8000&108\\
1527/8000&3059/16000&110\\
3059/16000&383/2000&110
\end{array}
\]
Para leer una instrucción se ordenan las aristas \((i,j)\), \(i<j\), primero por \(j=1,2,\ldots\) y luego por \(i=0,\ldots,j-1\). Un modelo se numera por la menor codificación binaria entre sus permutaciones. Las máscaras de una raíz auxiliar se ordenan por su entero creciente entre los independientes del tipo raíz. En las extensiones de dos sitios se codifican las dos máscaras en \(2k\) bits y su arista en el bit siguiente; se toma el menor orden de los dos sitios. La fila C lista índices de máscaras en la tabla ordenada. La condición de cobertura por tres vecindades la vuelve a comprobar el verificador directamente.

Para cada modelo \(G\), la suma ponderada de las filas es de la forma \(A_G+B_Gr+C_GK(r)+D_G(25r^2/16)\), con \(C_G,D_G\ge0\). Las funciones no afines son convexas: \((\sqrt r-1/5)^2=r+1/25-2\sqrt r/5\) es convexa, como lo son el cuadrado y el máximo de las dos ramas. Para mayorar la suma en todo un intervalo basta comprobar ambos extremos. El verificador redondea hacia arriba solamente las cotas de corte y realiza los demás cálculos sobre enteros o fracciones exactas. Por ejemplo, para comprobar \((\sqrt r-1/5)^2\le K_0\) basta \(r+1/25-K_0\le0\) o \((r+1/25-K_0)^2\le4r/25\).

En las tres cajas, el mayor residuo en todos los modelos y ambos extremos es estrictamente negativo. Así la esperanza también resultaría estrictamente negativa. En un contraejemplo estricto esa misma esperanza sería no negativa por 35.1, las identidades de densidad y los cuadrados condicionados. La contradicción prueba 36.1. Los multiplicadores se encontraron numéricamente; sólo el recuento entero y los signos racionales intervienen en la certificación.

**Dos recuentos del atlas.** atlas_cortes_locales.py construye cada orden añadiendo un vértice cuyo vecindario antiguo es independiente y toma un representante por órbita. Toda muestra sin triángulos aparece por inducción. contrastar_atlas_marcado.py contrasta el recuento fijando una tupla ordenada de raíces y agrupando las extensiones restantes por subconjuntos disjuntos. También enumera los 133.501 grafos etiquetados sin triángulos sobre siete posiciones y compara ese total con la suma de los tamaños de las órbitas. Los 107 representantes y los datos de las 2.546.386 entradas de las tablas, incluidas las necesarias para la dispersión, se contrastaron por las dos rutas. El certificado principal sólo usa los recuentos J, D, S y P. Los cálculos se reproducen con verificar_cortes_marcados.py pasando dual_cortes_siete.json como argumento. El signo por caja está en control_dual_cortes.json.

**Paso a graphons.** Muestrear grafos simples de un graphon TF da grafos TF casi seguramente. Sus densidades de aristas convergen y sus mínimos de energía convergen en corte, como se explica en el manuscrito 20.1. En el extremo de densidad multiplicar previamente el kernel por \(1-\epsilon\); pasar primero al límite de muestras y luego a \(\epsilon\downarrow0\). Alternativamente, las identidades condicionadas se pueden leer en la propia ley de muestreo. La primera vía evita identificar una arista fraccionaria con un corte físico determinista.
