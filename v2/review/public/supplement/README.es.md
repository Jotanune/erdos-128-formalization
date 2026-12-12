# Reconstrucción de los sumandos enteros

[English](README.md) · [Esquema de datos](terms/summands.json) · [Reproducción del archivo](../reproduction.json)

Este suplemento permite examinar la aritmética de la cota estricta de $23/1000$ para grafos ponderados libres de triángulos. Los cálculos son deterministas. Basta la biblioteca estándar de Python. El observador usa la interfaz de seguimiento de CPython 3.12. La comprobación de referencia se hizo con CPython 3.12.10 de 64 bits, con las aserciones habilitadas y un solo lector en ejecución en cada momento.

Compruébese primero el manifiesto SHA-256 externo. Extráigase íntegramente `erdos128-23-1000-certificates.zip` en un directorio nuevo, que denotamos por `ROOT`. Desde él, `python -I -S -B verify.py` ejecuta los lectores de los certificados. Para las comprobaciones adicionales, sitúese en el directorio de este suplemento. Sustitúyase `ROOT` por la ruta real y elíjanse rutas de salida nuevas fuera de la extracción.

~~~sh
python -I -S -B price_inventory.py ROOT --compare prices.json.gz
python -I -S -B verify_terms.py ROOT
python -I -S -B inverse_nine.py ROOT
python -I -S -B challenge_replay.py ROOT new-scratch
python -I -S -B collect_terms.py ROOT new-terms
python -I -S -B verify_terms.py ROOT new-terms
~~~

Los dos primeros comandos comprueban el índice y la suma. Los dos siguientes efectúan controles suplementarios. Los últimos reconstruyen todos los vectores desde los datos científicos y los cotejan con los de referencia. El manifiesto registra las huellas tanto del archivo comprimido como de los datos descomprimidos. Dos bibliotecas de compresión pueden dar archivos distintos. Se exige identidad byte a byte de los datos descomprimidos en la nueva exportación.

## Convención de signos

Los seis archivos `terms/A.jsonl.gz` a `terms/F.jsonl.gz` contienen un objeto JSON compacto por línea, en UTF-8 y con salto LF. Los índices empiezan en cero. Cada registro consta de un vector `v` de enteros de máximo común divisor uno y un multiplicador racional `num/den` en forma irreducible, con denominador positivo. La coordenada $k=410j+i$ corresponde al nodo $j$ y al grafo $i$ del vector `catalogue` de `CODEX_NATIVE_RESEARCH/density/S43/replay.json`. Hay tres nodos en A y B y dos en los cuatro casos restantes. El vector incluye las coordenadas nulas.

Para cada programa se parte del vector cero. Sobre **cada registro y cada coordenada** se realiza la siguiente operación, con enteros sin límite de precisión y tomando la parte entera inferior en la división.

~~~python
upper[k] -= (-10**30 * num * v[k]) // den
~~~

El multiplicador lleva incorporada la tarifa. Aplicarla una segunda vez alteraría la suma. Se redondea hacia arriba antes de sumar, también si la entrada es negativa. Una desigualdad física puede intervenir conjuntamente en varios nodos. Las posiciones correspondientes a nodos distintos son disjuntas, lo que permite agruparlas sin cambiar los redondeos. El resultado debe coincidir con las 5.740 celdas del conjunto de las seis tablas. La huella `table_sha256` se calcula sobre la matriz bidimensional en JSON compacto sin salto de línea final. El archivo `checks/check_join.json` del paquete identifica la ruta, la huella de archivo y el puntero a la tabla, que puede ser parte de un recibo mayor.

| Valor de `kind` | Número | Significado |
|---|---:|---|
| `price` | 10.951 | `id` corresponde a `programs[p].prices` de `prices.json.gz`, en orden A a F. El multiplicador es $\mathrm{fee}/(10^{14}\Vert v\Vert_\infty)$. |
| `guard` | 1.078 | `node` e `id` identifican una desigualdad de soporte y su tarifa. Se aplica la misma normalización. |
| `gram` | 672 | Los cuadrados de un bloque se suman antes de redondear. `squares` cuenta las filas del factor y `factor_sha256` identifica su matriz en JSON compacto. El divisor inicial es $8!\,10^{20}$. |
| `link` | 304 | `node` e `id` señalan el coeficiente con signo entre nodos consecutivos de Bernstein. El multiplicador incorpora $10^{-18}$ y la normalización del intervalo. |
| `objective` | 3 | Con $e$ aristas en el grafo muestreado, el término de densidad vale $-e/28$ en A y $e/28$ en D y E. En los otros tres casos se anula. |

El total de 13.008 registros incluye 23.660 cuadrados agrupados en bloques de Gram. Se cuentan aportaciones aritméticas, incluidas repeticiones y transportes. El número de teoremas matemáticos es una cuestión distinta.

Los punteros JSON siguen RFC 6901 y se aplican tras descomprimir los archivos. Así, `programs[1].prices[3079]` señala el precio de nueve posiciones común a los nodos de B. Las huellas de archivo se obtienen sobre los bytes originales. Las de registro emplean JSON compacto en UTF-8 con claves ordenadas. El prefijo `source_` puede identificar datos anteriores a un transporte o emplazamiento. Los vectores primitivos de `terms/` incorporan esas operaciones. El coeficiente exacto está en `num/den`.

## Alcance de los controles

El exportador observa los argumentos de las funciones de suma de los lectores 5, 26, 8, 18, 7 y 1, por ese orden. Las 52 filas adicionales del programa central proceden de las seis colecciones de recibos del lector 19. Se conservan intactos los fuentes. También se reconstruyen las desigualdades de soporte y los enlaces a partir de los tipos de seis posiciones, recorriendo las parejas borradas en cada grafo. El segundo comprobador lee los vectores agrupados, coteja factores y tarifas con el índice de procedencia y suma por cociente y resto. Por sí solo, ese cálculo deja pendiente la validez física de cada desigualdad.

En la comprobación de nueve posiciones se reconstruyen los grafos posibles desde dos banderas. Se enumeran todas las aristas entre las partes libres que evitan triángulos. Para un tipo de raíz $T$ de orden $k$ y sendos números $u,v$ de etiquetados distintos de las partes libres, cada grafo completo $H$ obtenido tiene multiplicidad
\[
  \frac{k!}{|\operatorname{Aut}T|}uv\,|\operatorname{Aut}H|.
\]
Al recorrer parejas sin ordenar se duplica la multiplicidad cuando las banderas son diferentes. Ambas comparten la identificación de las raíces. El censo y el contraste de isomorfismos de cocientes proceden de la comprobación independiente incluida en el archivo. Se reproducen 15.176 residuos y 17.220 coordenadas de catorce filas de la segunda tabla. Véase la [salida de referencia](inverse.sample.json). Un cálculo con un único `--root-size` sólo comprueba una parte.

Los controles negativos ensayan deliberadamente la desactivación de las aserciones y la alteración de archivos en un **directorio auxiliar nuevo**. El verificador debe rechazar los cinco casos. El guion comprueba asimismo un ejemplo de peso nulo y las incidencias registradas al cambiar una pendiente física o retirar precios. El lector 16 repite de forma independiente el ensayo de la pendiente. De estos controles no se deducen ni unicidad ni optimalidad. Los argumentos escritos y los teoremas externos de partición siguen formando parte de la prueba. La exportación puede servir para una verificación formal posterior. Su resultado no acredita por sí mismo el cierre en Lean.

