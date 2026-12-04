# Cota universal estricta en el extremo inferior de la banda

**Para todo grafo simple finito libre de triángulos y toda distribución de pesos no negativos de masa uno se tiene**
\[
 \beta(G,w)<\frac{49}{2000}-2^{-40}
 =\frac{3367254359939}{137438953472000}
 \simeq 0,0244999999990905053.
\]
El margen $2^{-40}$ mejora estrictamente el margen $2^{-7000000}$ del enunciado publicado. Es un corolario de la cobertura uniforme que el propio manuscrito documenta en el apéndice. El trabajo nuevo selecciona y formaliza el mejor extremo de la banda archivada. El umbral $489/20000$ sigue por debajo del resultado. [Manuscrito, línea 851](../../arxiv_suite_v2/main_paper/en/main_en.tex#L851) · [Prueba Lean 4.21](BandEndpoint.lean) · [Entrega congelada](ENDPOINT_FREEZE.json)

## Dependencias matemáticas y demostración

Se utilizan exactamente las tres entradas publicadas sobre cortes de grafos libres de triángulos que figuran en el teorema recibido. Son el coste universal $2/47$ y el coste $1/25$ en los regímenes abiertos $\rho<2486/10000$ y $\rho>3197/10000$, en la normalización dirigida de densidad de aristas del archivo. La reducción a grafos finitos ponderados y al símplex cerrado procede del teorema existente sobre un corte físico. El nuevo módulo expone como hipótesis las mismas interfaces de Balogh–Clemen–Lidický que la publicación. [Max cuts in triangle-free graphs](https://arxiv.org/abs/2103.14179) · [Unión física archivada](../../arxiv_suite_v2/lean_suite/Main_ForestArchiveUnion.lean)

El lector inferior demuestra que para cada racional $T\in[T_0-2^{-40},T_0]$ todas las hojas de la raíz pequeña satisfacen la exclusión física a $T$. Para la raíz grande, cada libro contiene una función de cobertura para **todo** $T$ de esa banda. La máscara total de los 19 libros cubre la raíz completa. Aplicar ambas coberturas al mismo $T$ y al mismo grafo da las hipótesis de la unión física. Su condición exterior $4899/200000\le T$ se cumple ya en el extremo inferior. Esto demuestra el resultado para toda la banda. En particular se puede poner $T=T_0-2^{-40}$. Finalmente $2^{40}<2^{7000000}$ prueba la mejora estricta en Lean. [Cobertura inferior](../../arxiv_suite_v2/lean_suite/Main_ForestArchiveLower.lean) · [Máscara total](../../arxiv_suite_v2/lean_suite/Main_ForestArchiveEntire.lean) · [Definición de banda](../../arxiv_suite_v2/lean_suite/Main_ForestThresholdBand.lean)

El exponente $7000000$ aparecía en una demostración anterior por propagación conservadora de altura y variación. El mayor presupuesto de esa ruta era 6272614 en los momentos directos. El certificado formal de banda se construyó después, con comprobación racional uniforme explícita. El corolario usa el cuantificador publicado de este segundo certificado y las mismas guardas. [Libro de alturas](../../arxiv_suite_v2/main_paper/en/anc/height-ledger.json)

## Auditoría independiente y alcance

El verificador Python ha recorrido el bosque de 189 + 98.886 hojas a partir del archivo histórico. Ha comparado cada evento con la cinta formal, reproducido los volúmenes de las dos raíces con fracciones y cotejado la posición de cada hoja con la máscara correspondiente o con el registro inferior. También ha cotejado los hashes de los 831 pares de módulos fuente/objeto en el cono de dependencias con el manifiesto del paquete científico extraído. Las desigualdades internas de los libros provienen de los teoremas de la suite. El replay Python independiente comprueba procedencia, integridad y cobertura topológica. El resultado numérico de los libros entra mediante sus comprobadores Lean originales. [Replay independiente](check_endpoint.py) · [Recibo](endpoint_replay.json)

El nuevo módulo compiló con Lean 4.21.0 y advertencias tratadas como errores. El control de axiomas imprime `propext`, `Classical.choice`, `Quot.sound` y `Lean.ofReduceBool`. Este último procede de los `native_decide` del bosque recibido. La demostración nueva y la comparación estricta no introducen axiomas. [Salida del kernel](endpoint_lean.log)

## Ensayos por debajo del extremo

El libro directo de 16.632 bloques exige explícitamente $d.\mathrm{target}\le\mathrm{bandBottom}$ y cada testigo almacena el valor del extremo original. Tras mover ese parámetro, ya en $T_0-2^{-39}$, todos los bloques infringen además al menos una comparación de techo o suelo de $2\mu$. Retocar únicamente la etiqueta de umbral no transfiere el certificado a una banda mayor. Las pruebas de regeneración de los testigos viven en el subdirectorio independiente. [Obstrucción exacta](extension/direct_test.json) · [Ensayos](extension/refresh.py)

