# Mitades dispersas en grafos libres de triángulos: cotas certificadas y pruebas formales

**Javier Núñez Gallego-Albertos** · Entrega científica **v1.0.0**, 4 de diciembre de 2026  
[English](README.md) · [Reproducción](REPRODUCING.md) · [Alcance de la verificación](VERIFICATION.md)

Este repositorio reúne cuatro artículos, sus demostraciones en Lean 4 y los certificados racionales exactos relativos al problema 128 de Erdős. El resultado principal es la cota ponderada universal

$$\boxed{\displaystyle \beta(G,w)<\frac{49}{2000}-2^{-7000000}.}$$

La prueba parte de los teoremas publicados de corte máximo de Balogh, Clemen y Lidický, expresados como entradas matemáticas externas. La deducción posterior y la instancia numérica íntegra del certificado de subdivisión racional están formalizadas. **La conjetura $\beta\le1/50$ sigue abierta.** Se trata de una entrega científica del autor, sin atribuirle revisión por pares ni validación de investigadores externos. Por indicación del autor, el repositorio se mantiene privado de momento.

## El problema y las convenciones

El problema pregunta si todo grafo finito simple sin triángulos, de orden $n$, contiene $\lfloor n/2\rfloor$ vértices que inducen a lo sumo $n^2/50$ aristas. Para pesos $w_v\ge0$ de suma uno, una mitad física es una ocupación $0\le f_v\le w_v$ de masa $1/2$. Escribimos

$$E(f)=\sum_{\{u,v\}\in E(G)}f_uf_v,\qquad\beta(G,w)=\min_fE(f),\qquad\rho=2E(w).$$

Cada arista no orientada se cuenta una sola vez. Los vértices de peso cero se pueden suprimir. Los artículos explican los pasos de desdoblamiento, continuidad y redondeo que relacionan esta formulación con las mitades discretas. El pentágono y el grafo de Petersen, con pesos uniformes, muestran la agudeza del valor conjetural $1/50$.

## Los cuatro artículos

| Artículo | PDF español | PDF inglés | Páginas EN / ES |
|---|---|---|---:|
| Cotas certificadas, métodos espectrales por conjuntos de nivel y barreras algorítmicas para subgrafos medios dispersos | [Español](main_paper/es/main_es.pdf) | [English](main_paper/en/main_en.pdf) | 40 / 42 |
| Bisección espectral exacta y mitades dispersas en grafos de Cayley centrales | [Español](companions/companion_01_cayley/es/cayley_es.pdf) | [English](companions/companion_01_cayley/en/cayley_en.pdf) | 10 / 10 |
| Rigidez y estabilidad extremales para mitades dispersas en grafones libres de triángulos | [Español](companions/companion_02_rigidity/es/rigidity_es.pdf) | [English](companions/companion_02_rigidity/en/rigidity_en.pdf) | 25 / 26 |
| Inercia espectral, balance lineal y restricciones estructurales sobre contraejemplos mínimos | [Español](companions/companion_03_inertia_structure/es/inertia_es.pdf) | [English](companions/companion_03_inertia_structure/en/inertia_en.pdf) | 15 / 16 |

Los fuentes LaTeX están junto a cada PDF. Cada directorio inglés contiene además su paquete `arxiv_*_en_source.tar.gz`, comprobado desde una extracción limpia, con bibliografía compilada y los anexos realmente citados. Estos ocho PDF y cuatro paquetes conservan exactamente los bytes de la cápsula final.

## Qué queda demostrado

La cota universal utiliza **99.075 hojas racionales**: **189** en una raíz y **98.886** en la otra. Se verifican la instancia completa, las subdivisiones, sus fronteras cerradas y el umbral desplazado exacto. El volumen cuatridimensional original es $19/58750$; compilar un lector general, por sí solo, no acreditaría esta cobertura.

Para el objetivo más fuerte $489/20000$, la frontera pasa de **123 a 57, 44, 19 y finalmente 16** orígenes. Los **17 certificados duales coloreados** enlazan **76.196 multiplicadores lineales positivos**, sus bloques de Gram, proyecciones y techos racionales con las ramas originales, y excluyen **867 hojas**. Al corte acordado permanecen **16 orígenes y 3.208 hojas abiertos**. Este avance regional no demuestra la cota universal $489/20000$.

El artículo principal recoge también las dos cotas regionales por cortes con sus hipótesis completas: topes de grado, conectividad y cuantificadores sobre cortes mínimos cuando corresponden. La transferencia espectral obtiene $q_{\rm SDP}\le15/188$ a partir del teorema publicado sobre el laplaciano sin signo; el techo $7/100$, agudo en Higman–Sims uniforme, usa una hipótesis más fuerte procedente del preprint citado. Las ventanas de densidad, la reparación del recorte impar, la recombinación por niveles y el redondeo aditivo mantienen sus propios supuestos. Los contraejemplos a políticas espectrales son fallos certificados de esas políticas, no de la conjetura de Erdős.

Los **42** controles seleccionados de la ventana crítica tienen presupuestos de mitades físicas menores que $3/125$; **31** de esos presupuestos no superan $1/50$. En el banco de 70 controles hay **62 óptimos exactos y 8 intervalos racionales**. El censo esférico tiene **1.945 entradas y 1.944 grafos ponderados etiquetados distintos**: dos entradas de Petersen coinciden al normalizar los pesos. Su máximo es $7/100$. Estos censos finitos no cubren todos los grafos.

El compañero de Cayley estudia fórmulas espectrales exactas bajo sus hipótesis de representación. El de rigidez demuestra la clasificación medible de igualdad y las transferencias de estabilidad con entradas externas explícitas. El de inercia establece restricciones estructurales y resultados de pegado, indicando los catálogos finitos y separadores que emplea. Los cálculos SDP sin colores de orden ocho se presentan como diagnóstico numérico, sin elevarlos a teoremas universales certificados racionalmente.

## Lean y reproducción

Se incluyen **2.537 módulos de investigación**, de los cuales **2.443 son nuevos y 94 históricos**, con **Lean 4.21.0** y Mathlib en el commit **`308445d7985027f538e281e18df29ca16ede2ba3`**. Las **7.329 declaraciones nuevas comprobadas** incluyen definiciones, lemas auxiliares, datos y comprobaciones de certificados: **no equivalen a 7.329 teoremas originales independientes**.

Los recibos conservan la salida literal de `#print axioms`. Se distinguen los fundamentos estándar (`propext`, `Quot.sound`, `Classical.choice`) de la evaluación compilada `Lean.ofReduceBool`, también cuando la dependencia se hereda: aparece en **1.068 declaraciones nuevas** y en **19 de los 94 módulos históricos**. Los teoremas publicados, las afirmaciones de preprints, la compacidad de grafones y los resultados finitos externos pertinentes figuran como hipótesis tipadas. No se ocultan obligaciones mediante axiomas propios o pruebas sin terminar.

La comprobación inicial de integridad es:

```sh
python3 tools/verify_publication.py
```

[REPRODUCING.md](REPRODUCING.md) detalla cómo descargar el soporte fijado y reconstruir las pruebas a un hilo y con 60 segundos por módulo. Los objetos de referencia sirven para comparar los resultados; no sustituyen la recompilación de los fuentes. Hay órdenes separadas para repetir los auditores racionales regionales y los ocho documentos. Los límites de la comprobación de inventario se explican en [VERIFICATION.md](VERIFICATION.md).

La cápsula original de **2.379.536.456 bytes** se conserva intacta en el PC, con SHA-256 **`ccfe843e4683fb265c745950a84e3d5ba70925451b00a38fd8b2218a8089d088`**. Supera los 2 GiB por archivo admitidos en una release de GitHub e incluye documentación histórica privada. No se ha subido íntegra. [DISTRIBUTION.md](DISTRIBUTION.md) describe la selección científica, el soporte necesario, las exclusiones y la preparación del depósito posterior en Zenodo.

## Antecedentes y anuncios recientes

La bibliografía distingue las cotas publicadas de Krivelevich, $1/36$, y [Razborov](https://doi.org/10.1070/SM9615), $27/1024$, del teorema de cortes de [Balogh–Clemen–Lidický](https://doi.org/10.1007/978-3-030-83823-2_82) y el resultado espectral publicado de [Balogh–Clemen–Lidický–Norin–Volec](https://doi.org/10.1137/22M150767X). La mejora espectral de [Cai–Chen–Zhang](https://arxiv.org/abs/2610.14503v1) se identifica como entrada de un preprint.

El [depósito de Sonny](https://gocheckyourself.org/reports/gcy-erdos128-0253-v1/), con manuscrito fechado el 27 de noviembre de 2026 y DOI [10.5281/zenodo.24632351](https://doi.org/10.5281/zenodo.24632351), anuncia $253/10000$ mediante contracciones racionales en Python, un núcleo finito y algebraico en Lean y pasos escritos sin revisión por pares. [Lluis Eriksson](https://airr.science/papers/ARR-2026-23V2TB4BYA9GZBG2/versions/v1/) anuncia el 3 de diciembre de 2026 las cotas $259/10000$ en orden siete y $251/10000$ en orden ocho; su [release](https://github.com/lluiseriksson/erdos-128-sparse-halves/releases/tag/v1.0.2) aporta puentes analíticos en Lean y verificación racional separada. Hemos contrastado el alcance declarado en esas fuentes, sin repetir íntegramente sus certificados ni atribuirles validación especializada externa. Nuestra deducción no depende de esos anuncios. [Consulta bibliográfica del 4 de diciembre](RELATED_WORK.md).

## Autoría, herramientas y derechos

Las búsquedas de certificados, los ensayos adversariales, el código verificador, la formalización y la redacción contaron con herramientas computacionales y asistencia de IA. Esa asistencia no constituye validación científica independiente. El autor único, como en los ocho artículos, es **Javier Núñez Gallego-Albertos**.

[CITATION.cff](CITATION.cff) recoge los datos de cita. No se ha asignado una licencia a la obra original del autor. Las dependencias conservan sus licencias en [runtime/licenses](runtime/licenses) y su atribución en [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md). La fecha del repositorio acredita la disponibilidad de sus archivos, no determina por sí sola la originalidad o validez matemática.

Siguen abiertos el umbral conjetural $1/50$, el cierre completo de $489/20000$ y la obtención de mecanismos físicos de redondeo con garantías universales suficientes. Las barreras y vías descartadas se conservan con ese alcance preciso.
