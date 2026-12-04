![Problema 128 de Erdős — mitades dispersas](docs/images/research-banner.svg)

# Mitades dispersas en grafos libres de triángulos

**Javier Núñez Gallego-Albertos** · [English](README.md) · [Zenodo](https://doi.org/10.5281/zenodo.24833292) · [Reproducción](REPRODUCING.md)

La cota universal actual asistida por ordenador es

$$\boxed{\beta(G,w)<\frac{477}{20000}=0{,}02385.}$$

La conjetura de **1/50 sigue abierta**. El resultado se refiere a grafos finitos simples libres de triángulos, con pesos reales no negativos de suma uno. Cada arista se cuenta una vez; una mitad física tiene masa 1/2 y está comprendida entre cero y los pesos dados.

**Demostración actual:** [PDF en español](current_release/papers/es/bound_477_20000_es.pdf) · [PDF en inglés](current_release/papers/en/bound_477_20000_en.pdf) · [certificados exactos](current_release/HYBRID_ERIKSSON_GLOBAL/ENTREGA_489/cases_477d20000/FREEZE.json) · [hipótesis físicas](current_release/HYBRID_ERIKSSON_GLOBAL/ENTREGA_489/DEPENDENCIAS_477.md).

## Resultado y verificaciones

| Componente | Alcance |
|---|---|
| Demostración escrita y certificados | 32 intervalos cerrados de densidad, 33 programas y 13.530 precios racionales negativos sobre 410 tipos |
| Comprobación de esta entrega | 189 archivos congelados, signos exactos, multiplicadores positivos, extremos de intervalos, casos complementarios y tablas concretas de Lean |
| Lean para la nueva cota | 33 módulos de signos compilados con Lean 4.21.0; hashes y registros literales de axiomas contrastados; **sigue pendiente el enlace completo del grafo a todas las filas físicas** |
| Cota formal anterior | Bosque universal completamente ensamblado para 49/2000 − 2⁻⁷⁰⁰⁰⁰⁰⁰, con entradas publicadas explícitas; un corolario posterior mejora el margen a 2⁻⁴⁰ |
| Validación externa | No se afirma revisión por pares ni validación especializada independiente |

El comprobador autentica los recibos archivados de otros contadores; no ejecuta de nuevo toda la reconstrucción de coeficientes físicos. El primer intento local alcanzó el límite de tiempo; una nueva ejecución compiló los 33 módulos y su conjunción dentro de 60 segundos por módulo, solo con axiomas estándar. [Recibos nuevos](lean_bound_477_20000/verification/fresh-compilation.json). [Alcance de los verificadores](VERIFICATION.md).

La nueva cota implica matemáticamente la antigua frontera de 489/20000. Los cuatro artículos fechados conservan su estado histórico de 16 orígenes y 3.208 hojas; esta nota lo actualiza sin modificar los certificados originales. Los umbrales experimentales menores no son nuevos teoremas universales. [Registro actual](current_release/CURRENT_RESULTS.md).

## Artículos y material de demostración

Se conservan sin cambiar sus bytes los cuatro artículos originales, sus ocho PDF, fuentes y cuatro paquetes arXiv. La nota bilingüe es el suplemento actual de la suite. Los resultados estructurales, espectrales, de Cayley y de barreras mantienen las hipótesis de sus enunciados.

| Artículo | Inglés | Español | Alcance del artículo fechado |
|---|---|---|---|
| Sparse halves: cuts, spectrum, SDP and formal barriers | [PDF](main_paper/en/main_en.pdf) · [LaTeX](main_paper/en/main_en.tex) | [PDF](main_paper/es/main_es.pdf) · [LaTeX](main_paper/es/main_es.tex) | General four-paper synthesis; read with the new bound note |
| Central Cayley graphs | [PDF](companions/companion_01_cayley/en/cayley_en.pdf) · [LaTeX](companions/companion_01_cayley/en/cayley_en.tex) | [PDF](companions/companion_01_cayley/es/cayley_es.pdf) · [LaTeX](companions/companion_01_cayley/es/cayley_es.tex) | Exact spectral bisection and arithmetic obstructions |
| Rigidity and stability | [PDF](companions/companion_02_rigidity/en/rigidity_en.pdf) · [LaTeX](companions/companion_02_rigidity/en/rigidity_en.tex) | [PDF](companions/companion_02_rigidity/es/rigidity_es.pdf) · [LaTeX](companions/companion_02_rigidity/es/rigidity_es.tex) | Equality models, local stability and measurable structure |
| Inertia and minimal counterexamples | [PDF](companions/companion_03_inertia_structure/en/inertia_en.pdf) · [LaTeX](companions/companion_03_inertia_structure/en/inertia_en.tex) | [PDF](companions/companion_03_inertia_structure/es/inertia_es.pdf) · [LaTeX](companions/companion_03_inertia_structure/es/inertia_es.tex) | Spectral inertia, balance, small supports and gluing |

## Reproducción

```sh
git clone https://github.com/Jotanune/erdos-128-formalization.git
cd erdos-128-formalization
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
python3 current_release/tools/verify_current_bound.py --report current-check.json
python3 tools/verify_publication.py
```

El primer comprobador usa solo la biblioteca estándar de Python y no inicia solvers. El segundo autentica la distribución y los recibos de aceptación de la suite formal anterior; no recompila Lean. [REPRODUCING.md](REPRODUCING.md) detalla el entorno fijado, las pruebas desde fuentes, las auditorías regionales exactas y la reconstrucción de documentos. Algunos scripts históricos contienen rutas locales, órdenes de solvers o configuraciones antiguas de hilos; los puntos de entrada admitidos se indican expresamente.

Las **2.537 fuentes formales**, incluidas 94 históricas, y las **7.329 declaraciones nuevas** pertenecen a la suite congelada anterior. Las declaraciones incluyen definiciones, datos y lemas auxiliares; no son otros tantos teoremas matemáticos originales independientes. Tampoco describen una formalización completa de la nueva cota.

## Atribución y alcance de confianza

[Créditos y referencias primarias](ACKNOWLEDGMENTS.md) · [Proyecto de comprobación de signos en Lean 4.21.0](lean_bound_477_20000/README.md)

La prueba actual reutiliza y extiende [la construcción y el contador MIT de Lluis Eriksson](https://github.com/lluiseriksson/erdos128-matching-intersection), revisión `b4e09ef25b7f0998e0ae1c01c39f795f07902fdb`, conservando sus avisos. [Trabajos relacionados](RELATED_WORK.md) distingue resultados publicados, reivindicaciones de autor y evaluación por modelos. Se explicitan las estimaciones de Balogh–Clemen–Lidický donde se utilizan; las consecuencias de BCLNV publicado, del preprint CCZ y de leyes externas de redondeo siguen separadas.

Se usaron herramientas computacionales y asistencia de IA en exploración, código, pruebas formales y redacción. Esto no sustituye las verificaciones declaradas. Los registros distinguen los fundamentos estándar de Lean y la evaluación compilada de enumeraciones finitas. No se asigna una licencia nueva al trabajo original del autor; se conservan las [licencias de terceros](THIRD_PARTY_NOTICES.md).

## Versiones, acceso y cuestiones abiertas

La [nueva versión en Zenodo](https://doi.org/10.5281/zenodo.24833292) recoge la cota actual y su demostración. La [anterior](https://doi.org/10.5281/zenodo.24823078) conserva la cápsula de 2,38 GB, SHA-256 `ccfe843e4683fb265c745950a84e3d5ba70925451b00a38fd8b2218a8089d088`. Las [releases de GitHub](https://github.com/Jotanune/erdos-128-formalization/releases) mantienen los artefactos versionados. GitHub es ahora **público** por indicación del autor. Zenodo conserva la restricción de acceso elegida; las notas de demostración y los certificados fuente son públicos en este repositorio.

Siguen pendientes 1/50, el puente completo de las nuevas filas físicas en Lean y la validación especializada independiente. Los ensayos y métodos descartados se conservan como registros, no como teoremas aceptados. [CITATION.cff](CITATION.cff) contiene la atribución y [DISTRIBUTION.md](DISTRIBUTION.md), el inventario y los criterios de integridad.
