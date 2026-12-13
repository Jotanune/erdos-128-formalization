# Mitades dispersas en grafos sin triángulos

[Guía de lectura](QUICKSTART.es.md) · [Mapa de teoremas](FORMAL_MAP.md) · [Auditoría](AUDIT_FINAL.md)

Candidato local para revisión. El DOI y los enlaces de descarga identifican la edición pública original.

**Javier Núñez Gallego-Albertos** · [English](README.md) · [Depósito científico](https://doi.org/10.5281/zenodo.25121164) · [Descargar la versión 2.0.0](https://github.com/Jotanune/erdos-128-formalization/releases/tag/v2.0.0)

**Todo grafo sin triángulos de orden $n>0$ contiene $\lfloor n/2\rfloor$ vértices que inducen menos de $23n^2/1000$ aristas.** La demostración admite pesos reales, incluidos los nulos. El [problema 128 de Erdős](https://www.erdosproblems.com/128) pide una mitad con a lo sumo $n^2/50$ aristas. Esa conjetura sigue abierta.

[Leer la demostración](v2/documents/bound/es/bound_es.pdf) · [Enunciado en Lean](v2/formal/src/Bound23/Final.lean) · [Reproducir los cálculos](REPRODUCING.md) · [Examinar las hipótesis](VERIFICATION.md) · [Alcance de las pruebas formales](v2/COMPUTATION.md)

## Por qué aparece la constante 1/50

Distribuyamos la masa a partes iguales entre cinco clases independientes y unamos por completo las clases consecutivas de un pentágono. Numeremos las clases del 1 al 5 en orden cíclico. Las clases 1 y 3 y la mitad de la 4 suman masa $1/2$. Solo contribuyen al coste las aristas de la clase 3 a la 4, que dan $1/50$. En este ejemplo no cabe rebajar el coste. La pregunta es si en cualquier grafo sin triángulos se puede encontrar una mitad al menos tan dispersa.

Sea $G$ un grafo simple finito sin triángulos, con $w_v\ge 0$ y $\sum_v w_v=1$. Contamos cada arista una sola vez. Probamos que

$$
\beta(G,w)=\min_{\substack{0\le f_v\le w_v \\ \sum_v f_v=1/2}}
\sum_{\{u,v\}\in E(G)}f_u f_v < \frac{23}{1000}.
$$

El paso al grafo sin pesos consiste en redondear una mitad de masa exactamente $1/2$. Se obtiene así el enunciado con la parte entera de $n/2$, sin condiciones de divisibilidad. La desigualdad no estricta incluye el grafo vacío.

## Cómo se demuestra

Supongamos que toda mitad cuesta al menos $23/1000$. Muestreamos unos pocos vértices de forma independiente y **con reemplazo**, registramos sus adyacencias y construimos selecciones provisionales a partir de sus vecindades. La dificultad está en acotar cuánto cuesta ajustar la masa a $1/2$. El [teorema de selección con marginales prescritas](v2/documents/fixed_mass/es/fixed_mass_es.pdf) permite reservar parte del grafo para ese ajuste. Las desigualdades resultantes, combinadas con cuadrados condicionales, dan una estimación inferior. En cada uno de seis intervalos cerrados de densidad, un cálculo exacto proporciona una cota superior estrictamente menor para la misma expresión.

Ambas estimaciones operan sobre **los mismos 13.008 sumandos**. Lean deduce las restricciones a partir de las muestras del grafo, identifica sus coeficientes y obtiene la contradicción. El [teorema final](v2/formal/src/Bound23/Final.lean) parte del grafo, la ausencia de triángulos y los pesos de probabilidad. Las estimaciones de particiones de [Balogh, Clemen y Lidický](https://doi.org/10.1016/j.ejc.2023.103841) que usa la exposición se [demuestran en la propia biblioteca](v2/formal/src/Balance/Main.lean). Para cálculos finitos grandes se emplea evaluación compilada en Lean 4.21.0. Esto exige confiar también en el compilador, dependencia que figura como `Lean.ofReduceBool`. Se conservan las [salidas literales de axiomas](v2/reference/print-axioms.txt) y la [revisión aritmética interna con verificadores independientes](v2/review/public/REVIEW.es.md).

## Nueve artículos

Cada título abre el PDF en español. Las versiones inglesas conservan la numeración matemática. El [índice de artículos](v2/ARTICLES.md) reúne fuentes, paquetes para envío, enunciados formales y dictámenes internos.

| Artículo | Resultado principal | Inglés |
|---|---|---|
| [Mitades dispersas por debajo de 23/1000](v2/documents/bound/es/bound_es.pdf) | La cota estricta para grafos ponderados y su corolario discreto | [EN](v2/documents/bound/en/bound_en.pdf) |
| [Selecciones de masa fija](v2/documents/fixed_mass/es/fixed_mass_es.pdf) | Coste esperado óptimo $8h^3/(27M)$ para elegir masa $h$ de una masa total $M$ | [EN](v2/documents/fixed_mass/en/fixed_mass_en.pdf) |
| [La frontera del tercio](v2/documents/third/es/third_es.pdf) | Cota $1/50$ bajo un déficit medio suficientemente pequeño y rigidez para grado mínimo al menos $1/3$ | [EN](v2/documents/third/en/third_en.pdf) |
| [Perfil de bipartización](v2/documents/petersen_profile/es/petersen_profile_es.pdf) | Curva óptima hasta coste interno $3/100$ y estabilidad lineal del grafo de Petersen | [EN](v2/documents/petersen_profile/en/petersen_profile_en.pdf) |
| [Cortes máximos y momentos de vecindades](v2/documents/cut_height/es/cut_height_es.pdf) | Condiciones suficientes de tercer orden para $1/50$ | [EN](v2/documents/cut_height/en/cut_height_en.pdf) |
| [Tres colores](v2/documents/three_colours/es/three_colours_es.pdf) | Cota estricta de $1/50$ con una 3-coloración y a lo sumo $4859n^2/40000$ aristas | [EN](v2/documents/three_colours/en/three_colours_en.pdf) |
| [Caminos inducidos y cuadriláteros](v2/documents/paths/es/paths_es.pdf) | Extensión de caminos y caracterización de la igualdad en una cota de cuadriláteros dependiente de la densidad | [EN](v2/documents/paths/en/paths_en.pdf) |
| [Baja densidad](v2/documents/density/es/density_es.pdf) | Cota estricta de $1/50$ en grafos sin triángulos con a lo sumo $7751n^2/80000$ aristas y extensión ponderada con aristas fraccionarias | [EN](v2/documents/density/en/density_en.pdf) |
| [Un cuadrado cíclico en ocho vértices](v2/documents/eight/es/eight_es.pdf) | Una ley intercambiable disociada sin triángulos satisface las pruebas con raíces comunes hasta orden ocho y carece de extensión intercambiable infinita | [EN](v2/documents/eight/en/eight_en.pdf) |

Algunos enunciados se refieren a grafones generales. En la [guía de verificación](VERIFICATION.md) se precisa, artículo por artículo, hasta dónde llegan las pruebas en Lean y qué argumentos de teoría de la medida o estabilidad se dan por escrito.

## Comprobación y cita

La revisión `v2.0.0` incluye los nueve artículos y los archivos fuente de Lean. Con Python 3.12, `python3 -I -S -B v2/tools/verify.py` comprueba el inventario de fuentes y los recibos archivados. Para reproducir los cálculos, descarga los [tres archivos complementarios](DISTRIBUTION.md) con los datos numéricos, los verificadores exactos y los recibos de compilación. Las [instrucciones](REPRODUCING.md) indican cómo reconstruir las pruebas desde cero, seguir las dependencias de cada teorema y regenerar los PDF. No hace falta un optimizador.

Para citar un resultado, indica **Javier Núñez Gallego-Albertos**, el título del artículo, la versión 2.0.0 y [doi:10.5281/zenodo.25121164](https://doi.org/10.5281/zenodo.25121164). [BibTeX](v2/articles.bib) · [Datos de cita](CITATION.cff) · [Versiones anteriores](PUBLICATION_STATUS.md) · [Cambios](v2/CHANGELOG.md)

Los artículos se presentan como prepublicaciones. Se utilizaron herramientas computacionales y asistencia de IA en la exploración matemática, la programación de pruebas, la redacción y la revisión interna. Los dictámenes proceden del propio proyecto. No se reivindica revisión científica externa ni prioridad. El número de declaraciones de Lean mide el tamaño del código y no equivale al número de contribuciones originales.

[Bibliografía y trabajos relacionados](RELATED_WORK.md) · [Créditos](ACKNOWLEDGMENTS.md) · [Avisos de terceros](THIRD_PARTY_NOTICES.md) · [Inventario histórico](v2/heritage/INVENTORY.md)

Se conservan los cuatro artículos anteriores, sus resultados espectrales y estructurales y el depósito de $477/20000$, cada uno con su alcance original. La reducción hacia $229/10000$ es parcial. No se ha asignado una licencia nueva a la obra original del autor.
