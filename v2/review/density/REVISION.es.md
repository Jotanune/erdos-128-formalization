# Revisión de las selecciones adaptativas a densidad baja

**Dictamen interno favorable** para las dos ediciones. La demostración escrita y los certificados exactos establecen
\[
  \beta\ge b\ge1/50 \quad\Longrightarrow\quad
  \rho>(7751/800)b .
\]
La hipótesis admite pesos reales nulos e intensidades simétricas entre cero y uno, con diagonal nula y soporte sin triángulos. La densidad cuenta dos orientaciones y el coste de una mitad cuenta cada arista una sola vez. Para grafos ordinarios de orden positivo se obtiene una mitad entera de coste estrictamente inferior a \(n^2/50\) si \(80000e(G)\le7751n^2\), también en orden impar.

La revisión reconstruyó la prueba y las dos comprobaciones finitas con un lector propio, sin cargar los scripts del manuscrito. Se trata de un control interno con asistencia de IA. Quien lo realizó colaboró antes en la formalización del lema de selección de masa fija, que aquí se identifica como dependencia. La evaluación del artículo de densidad no sustituye al examen independiente de aquel lema.

## Control matemático

La fila \(A_{ij}Q_j\) es una submedida de \(Q\) con soporte independiente. La pérdida de energía al retirar parte de la fila carece de término cuadrático. Al sumar e intercambiar los dos índices se usa una sola intensidad. En el primer contacto, la masa corta debe ser positiva. El grado cero aporta exactamente cero, y la positividad de la media \(F\) obliga a que haya una fila corta de grado positivo. La estimación de la varianza y el cuadrado integrado dan \(2t(F-sr)-st^2\le yr^2\). Se puede tomar \(t=0\) si la elección libre fuese negativa. Al aumentar \(k\) manteniendo fijo \(k-s\), decrece \(d-s\), y \(4f(s)<sy\le\ell^2\) permite el paso estricto. Al entrar en el tramo cúbico, el salto es descendente y se conserva la continuidad por la izquierda. La tangente usa la prolongación polinómica. Los signos estrictos en compactos justifican el paso a una hipótesis no estricta por aproximación.

Para masas complementarias, la ley de masa fija se aplica con \(M=(1+y)/2\) y \(t=y/2\). Su coste esperado es a lo sumo \(2y^3/(27(1+y))\). Se puede recurrir al grafo soporte para acotar este coste interno. El coste cruzado esperado exige la matriz original, y vale \(y(\rho/2-E(W)-E(V'))/(1+y)\), aun cuando las dos submedidas se solapen. Al despejar se obtiene el factor \(4/27\) de la estimación de la parte menor. Se comprobaron los dos signos y los extremos \(0,2K,1\). El denominador \(1-y\) solo se usa hasta \(2K\).

Cada par de posiciones toma su propio indicador aun cuando sus imágenes se repitan. Si son iguales entre sí, el indicador del par es cero. Las dos firmas son condicionalmente independientes dados los sitios y las raíces. El término que domina la curvatura es no negativo tras promediar. No hace falta que lo sea en cada muestra. La identidad de cuadrados también cubre la anulación simultánea de las dos formas.

## Reconstrucción exacta

La interpolación racional en la base de Bernstein recupera \(8,1,2,32,1\) celdas estrictamente positivas para los cinco perfiles. Los 334 precios se verifican en 5.693 intervalos cerrados, con profundidad máxima 23. El precio separado del ejemplo, con parámetro \(969/5000\), requiere 17 intervalos.

La comprobación independiente escoge primero el subconjunto de las raíces y después todos sus etiquetados canónicos. Las columnas se obtienen restringiendo los grafos de ocho posiciones. Las 1.690 columnas de los 48 bloques se descomponen en \(7+91+608+984\). Las 76 filas de densidad, 717 elecciones de seis raíces, 1.153 elecciones fijas y 419 adaptativas se evalúan sin mezclar el orden de los pares libres. Los \(2.413\times410\) términos se redondean hacia arriba por separado. Ambos máximos se alcanzan únicamente en el índice 402. Los valores son \(-419607095236\) y \(-419607095666135867247439\).

La primera fila, en unidades enteras, tiene norma máxima 147 y vale \(-112\) en el grafo vacío. Al restaurar el peso preliminar \(25510742\) se obtiene allí \(4981761850967\) en la malla de \(10^{-18}\). Es el único grafo que falla en aquella lista. El lector empieza por el peso definitivo \(760510742\) y reconstruye todos los totales corregidos. Los seis campos matemáticos del archivo de partida se conservaron íntegros.

En el ejemplo de separación, una eliminación entera en el orden contrario al del artículo da dieciséis menores principales iniciales positivos y exactamente el cociente negativo impreso. La separación se refiere a los multiplicadores escalares con precio y decisión inicial fijos, dentro de una relajación. No se afirma que la ley se realice por un grafo.

## Alcance y reproducción

Las versiones incluyen los mismos 448 fragmentos matemáticos, ocho pares de enunciado y demostración, 38 etiquetas, 13 entradas bibliográficas y los mismos anexos. Se cotejaron las cifras declaradas en las fuentes de AminAhantab, connoranderson, qper74 y las tres intervenciones citadas de faddat. No se certifican esas demostraciones ajenas. El registro de compilación consigna 12 páginas en inglés y 13 en español y reproducción idéntica de cada PDF desde su fuente empaquetada.

## Redondeo por rotulación y verificación formal

En el cálculo dirigido se redondea antes de promediar. Los factores positivos de normalización se cancelan en cada fila. Al pasar del recuento por subconjuntos de seis raíces al recuento ordenado se recupera el factor \(2|\operatorname{Aut}(T)|\) para cada patrón. El lector comprueba las identidades en los 410 grafos. Agrupa las contribuciones iguales, toma el techo y restituye su multiplicidad. Los productos de Gram ya son enteros en la escala \(8!\,10^{20}\). El error acumulado en cada grafo es inferior al número de términos lineales no nulos, positivo en todos ellos. Con multiplicidades, hay 687.491.816 términos de esa clase. El cotejo con las cotas superiores de treinta decimales da máximo único \(-1691855809724515200\) en el grafo 402, de grados \(0,0,1,1,1,1,1,5\).

Un segundo lector decodifica los 93 archivos binarios usados por Lean. Los 48 factores coinciden tras trasponerlos y las 98.068 entradas corresponden a sus productos por columnas. Se verificaron 2.551 índices admisibles de banderas, las 334 tarifas racionales, 76 restricciones de densidad y las 717 y 1.572 compras de seis y cuatro posiciones. Se incluyeron las 71.040 entradas de las máscaras y las razones de escala. Las 66.979 posiciones de las 45 tablas de costes aparecen en la reconstrucción. Al sustituir los cálculos directos por los valores almacenados se obtienen exactamente los mismos 410 enteros.

La prueba parte de `L128.Balance.selection` en el soporte simple, con capacidades no negativas de masa total \(M>0\) y \(0\le t\le M\). Para \(-w\le p\le w\), `L128.Tariff.transfer` intercambia \((w+p)/2\) y \((w-p)/2\) si la masa de \(p\) es negativa. También se cubre el caso de masa nula. `L128.Tariff.rates_valid` justifica ambos signos y proporciona `L128.Density.certified`. Cada compra exige verificar la pertenencia a la lista y la igualdad de sus coeficientes racionales. Se condiciona por las raíces para las compras y las formas de Gram. Los índices aleatorios de los pares no ordenados se permutan junto a las posiciones de la muestra, incluso si se repiten vértices. Una consulta fallida no puede superar la comprobación de signo. `Data.checked` y `Data.all_negative` verifican los datos y la negatividad de las órbitas. La suma entera es a lo sumo \(-1\) en cada muestra, en contradicción con su esperanza no negativa.

Los seis enunciados finales de `L128.Density` no incluyen como hipótesis una desigualdad externa sobre grafos, la validez de las filas ni una identidad del certificado. En `weighted` se admite cualquier soporte sin triángulos que contenga todas las entradas no nulas. En `intensities` la hipótesis incluye \(i=j=k\), lo que obliga a anular la diagonal. El factor \(1/(50b)\) solo modifica las intensidades. `physical` y `simple` dan mitades de coste estrictamente inferior en el intervalo cerrado de densidades. `original` usa la notación de grafos simples ponderados y `ordinary` emplea la parte entera de la mitad del orden y la condición entera de aristas indicada al principio.

Se cotejaron las fuentes, entradas, recibos y objetos de 441 módulos con Lean 4.21.0. Hubo 729 consultas de axiomas, 79 que muestran evaluación compilada y 52 llamadas a `native_decide`. En las seis firmas terminales aparece `[propext, Classical.choice, Lean.ofReduceBool, Quot.sound]`. Se registraron advertencias de estilo o de obsolescencia en nueve módulos. El control de recibos no reemplaza la reconstrucción limpia. El ejemplo de separación sigue siendo un cálculo racional independiente de la prueba formal.

## Reproducción del dictamen

Las instrucciones y los comandos completos figuran en `REVIEW.md`. El lector `independent.py` solo necesita los dos archivos de datos de una carpeta `anc` y la biblioteca estándar de Python. `check_directed.py` calcula los valores redondeados por rotulación. `check_tables.py` enlaza las entradas binarias de Lean con los datos publicados. `check_editions.py` coteja los dos paquetes fuente sin ejecutar los programas que contienen y `check_formal.py` recorre las dependencias de la prueba. Las salidas de referencia son `independent.json`, `directed.json`, `tables.json`, `editions.json` y `formal.json`. Las huellas de procedencia y los archivos de las ediciones se recogen en `provenance.json`.
