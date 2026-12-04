<p align="center">
  <img src="docs/images/research-banner.svg" alt="Problema 128 de Erdős — Mitades dispersas en grafos libres de triángulos. Javier Núñez Gallego-Albertos." width="100%">
</p>

<p align="center">
  <a href="README.md">English</a> ·
  <a href="main_paper/es/main_es.pdf">Artículo principal</a> ·
  <a href="#los-cuatro-artículos">Todos los artículos</a> ·
  <a href="REPRODUCING.md">Reproducción</a> ·
  <a href="https://github.com/Jotanune/erdos-128-formalization/releases/tag/v1.0.0">Versión v1.0.0</a>
</p>

# Problema 128 de Erdős: cotas certificadas y pruebas formales

**Javier Núñez Gallego-Albertos**  
Cuatro artículos en español e inglés, acompañados de formalizaciones en Lean 4, certificados racionales exactos y archivos de verificación reproducible. Entrega científica: **4 de diciembre de 2026**.

El resultado principal es la cota ponderada universal

$$
\boxed{\displaystyle \beta(G,w)<\frac{49}{2000}-2^{-7000000}.}
$$

La demostración parte de los **teoremas publicados de corte máximo de Balogh, Clemen y Lidický**, formulados como entradas externas explícitas. La deducción matemática posterior y la instancia completa del certificado de **99.075 hojas** están enlazadas en Lean.

**La conjetura $\beta\le1/50$ sigue abierta.** Tampoco está cerrado el objetivo universal más fuerte $489/20000$.

## El problema

El [problema 128 de Erdős](https://www.erdosproblems.com/128) pregunta si todo grafo finito simple sin triángulos, de orden $n$, contiene $\lfloor n/2\rfloor$ vértices que inducen a lo sumo $n^2/50$ aristas.

Para pesos normalizados $w_v\ge0$, $\sum_vw_v=1$, una **mitad física** es una ocupación $0\le f_v\le w_v$ con $\sum_vf_v=1/2$. Escribimos

$$
E(f)=\sum_{\{u,v\}\in E(G)}f_uf_v,
\qquad \beta(G,w)=\min_f E(f),
\qquad \rho=2E(w).
$$

Cada arista no orientada se cuenta una sola vez. Los artículos justifican el paso entre esta formulación y los subconjuntos de vértices mediante desdoblamiento, continuidad y redondeo. El pentágono y el grafo de Petersen, con pesos uniformes, alcanzan el valor conjetural $1/50$.

## Los cuatro artículos

| Artículo | Contenido | Español | English |
|---|---|---|---|
| **Cotas certificadas, métodos espectrales por conjuntos de nivel y barreras algorítmicas** | Cota universal, descomposición racional, redondeo físico, SDP y contraejemplos a políticas | [PDF · 42 págs.](main_paper/es/main_es.pdf) · [LaTeX](main_paper/es/main_es.tex) | [PDF · 40 págs.](main_paper/en/main_en.pdf) · [LaTeX](main_paper/en/main_en.tex) |
| **Bisección espectral exacta y mitades dispersas en grafos de Cayley centrales** | Fórmulas espectrales exactas, vectores propios de signos y racionalidad | [PDF · 10 págs.](companions/companion_01_cayley/es/cayley_es.pdf) · [LaTeX](companions/companion_01_cayley/es/cayley_es.tex) | [PDF · 10 págs.](companions/companion_01_cayley/en/cayley_en.pdf) · [LaTeX](companions/companion_01_cayley/en/cayley_en.tex) |
| **Rigidez y estabilidad extremales para mitades dispersas en grafones libres de triángulos** | Clasificación medible de igualdad, cocientes por defectos y estabilidad | [PDF · 26 págs.](companions/companion_02_rigidity/es/rigidity_es.pdf) · [LaTeX](companions/companion_02_rigidity/es/rigidity_es.tex) | [PDF · 25 págs.](companions/companion_02_rigidity/en/rigidity_en.pdf) · [LaTeX](companions/companion_02_rigidity/en/rigidity_en.tex) |
| **Inercia espectral, balance lineal y restricciones estructurales sobre contraejemplos mínimos** | Inercia, balance, soportes pequeños, separadores y pegado de modelos | [PDF · 16 págs.](companions/companion_03_inertia_structure/es/inertia_es.pdf) · [LaTeX](companions/companion_03_inertia_structure/es/inertia_es.tex) | [PDF · 15 págs.](companions/companion_03_inertia_structure/en/inertia_en.pdf) · [LaTeX](companions/companion_03_inertia_structure/en/inertia_en.tex) |

Cada directorio inglés contiene un **paquete de fuentes para arXiv**, comprobado desde una extracción limpia, con bibliografía compilada y los anexos citados. Los ocho PDF y los cuatro paquetes conservan los bytes de la entrega científica congelada.

## Resultados y alcance

| Resultado | Ámbito y evidencia |
|---|---|
| **Cota universal con margen explícito** | Entradas publicadas sobre cortes; **99.075 hojas exactas**, repartidas en 189 + 98.886, con fronteras cerradas de las subdivisiones y umbral desplazado |
| **Avance hacia $489/20000$** | Frontera **123 → 57 → 44 → 19 → 16**; **17 duales coloreados**, 76.196 multiplicadores lineales positivos, bloques de Gram y proyecciones enlazados con las ramas originales; **867** hojas de entrada excluidas |
| **Transferencia espectral** | $q_{\mathrm{SDP}}\le15/188$ a partir del teorema publicado sobre el laplaciano sin signo; $q_{\mathrm{SDP}}\le7/100$ bajo la hipótesis más fuerte del preprint citado, agudo en Higman–Sims uniforme |
| **Construcción de mitades físicas** | Ventanas de densidad mediante cortes, reparación del recorte impar, recombinación por niveles y redondeo aditivo, cada uno con sus hipótesis |
| **Teoremas estructurales** | Fórmulas exactas en Cayley, rigidez y estabilidad medibles, restricciones de inercia y balance y pegado de modelos; las entradas externas de clasificación, catálogo y compacidad permanecen explícitas |
| **Barreras algorítmicas** | Contraejemplos exactos a políticas espectrales y martingalas determinadas; refutan esas políticas, no la conjetura de Erdős |

El artículo principal recoge las dos cotas regionales por cortes con sus hipótesis completas de grado, conectividad y cortes mínimos. Para el objetivo más fuerte permanecen **16 orígenes y 3.208 hojas abiertos** al corte de investigación acordado.

Los controles finitos mantienen su propio alcance: los **42/42** controles seleccionados de la ventana crítica tienen presupuestos de mitades físicas menores que $3/125$, y **31** presupuestos no superan $1/50$. El banco de 70 controles contiene **62 óptimos exactos y 8 intervalos racionales**. El censo esférico tiene **1.945 entradas y 1.944 grafos ponderados etiquetados distintos**, con máximo $7/100$; dos entradas de Petersen coinciden tras normalizar los pesos. Los diagnósticos SDP sin colores de orden ocho se presentan como **evidencia numérica**.

## Verificación formal

| Componente | Inventario de la entrega |
|---|---|
| Lean | **4.21.0** |
| Mathlib | Commit <code>308445d7985027f538e281e18df29ca16ede2ba3</code> |
| Módulos de investigación | **2.537**: 2.443 nuevos + 94 históricos |
| Declaraciones nuevas comprobadas | **7.329**, incluidas definiciones, lemas auxiliares, datos y comprobaciones de certificados |
| Registro de axiomas | Salida literal de <code>#print axioms</code> y recibos de compilación por módulo |

**7.329 declaraciones no equivalen a 7.329 teoremas originales independientes.**

Los recibos distinguen los fundamentos estándar —<code>propext</code>, <code>Quot.sound</code>, <code>Classical.choice</code>— de la evaluación compilada mediante <code>Lean.ofReduceBool</code>. Esta última aparece directa o transitivamente en **1.068 declaraciones nuevas** y en **19 módulos históricos**. Las entradas matemáticas externas figuran como hipótesis tipadas de los resultados pertinentes. La biblioteca no utiliza <code>sorry</code>, <code>admit</code> ni declaraciones de axiomas propios.

El [alcance y la base de confianza](VERIFICATION.md), el [manifiesto formal](audit/lean_suite_manifest.json), los [fuentes nuevos](proofs/suite/) y los [históricos](proofs/historical/) permiten examinar esa distinción. La comprobación de archivos autentica la evidencia archivada; la elaboración de las pruebas se ejecuta por separado.

## Reproducir la entrega

Con acceso al repositorio, GitHub CLI y Python 3.11 o posterior:

~~~sh
gh repo clone Jotanune/erdos-128-formalization
cd erdos-128-formalization
git checkout v1.0.0
python3 tools/verify_publication.py
~~~

Para la reconstrucción completa, descarga el soporte fijado y sigue [REPRODUCING.md](REPRODUCING.md). Allí se separan las órdenes de **elaboración nueva de las pruebas Lean**, **repetición racional de los certificados regionales** y **reconstrucción de los ocho artículos y los cuatro paquetes arXiv**. Lean trabaja con un módulo y un hilo cada vez; los objetos publicados sirven de referencia para comparar, no de entradas de prueba.

La [release](https://github.com/Jotanune/erdos-128-formalization/releases/tag/v1.0.0) incluye los cuatro PDF ingleses, los cuatro paquetes arXiv, el bosque universal, los 17 duales, los manifiestos, las sumas de comprobación y el soporte. [PUBLICATION_MANIFEST.json](PUBLICATION_MANIFEST.json) registra rutas y hashes SHA-256. La cápsula científica original se conserva intacta fuera de GitHub; [DISTRIBUTION.md](DISTRIBUTION.md) recoge su hash, la selección distribuida y el plan de depósito en Zenodo.

La documentación de <code>main</code> puede mejorar; **la etiqueta v1.0.0 y sus archivos científicos permanecen congelados**.

## Bibliografía y preguntas abiertas

Se distinguen los antecedentes publicados —$1/36$ de Krivelevich y [$27/1024$ de Razborov](https://doi.org/10.1070/SM9615)— de los teoremas publicados de [cortes](https://doi.org/10.1007/978-3-030-83823-2_82) y [espectro](https://doi.org/10.1137/22M150767X) empleados aquí. La entrada espectral más fuerte de [Cai–Chen–Zhang](https://arxiv.org/abs/2610.14503v1) se identifica como resultado de un preprint.

El [depósito de Sonny de noviembre de 2026](https://gocheckyourself.org/reports/gcy-erdos128-0253-v1/) anuncia $253/10000$; el [manuscrito de Lluis Eriksson del 3 de diciembre de 2026](https://airr.science/papers/ARR-2026-23V2TB4BYA9GZBG2/versions/v1/) anuncia $259/10000$ en orden siete y $251/10000$ en orden ocho. [RELATED_WORK.md](RELATED_WORK.md) recoge el alcance declarado de sus pruebas y verificadores y su estado de revisión. No hemos repetido íntegramente sus certificados, y nuestros resultados no dependen de ellos.

Las principales metas abiertas son la **conjetura exacta de $1/50$**, las **regiones restantes de $489/20000$** y los mecanismos de redondeo físico con garantías universales de balance suficientes. Los fallos certificados de las políticas estudiadas delimitan esos métodos; no resuelven la conjetura.

## Autoría, transparencia y cita

El autor científico único es **Javier Núñez Gallego-Albertos**. Las búsquedas de certificados, los ensayos adversariales, el código verificador, la formalización y la redacción contaron con herramientas computacionales y asistencia de IA. Esta entrega procede del autor; ni la verificación automática ni la asistencia de IA constituyen revisión por pares o validación especializada independiente.

[CITATION.cff](CITATION.cff) proporciona los datos de cita de la entrega; las bibliografías de los artículos atribuyen los resultados previos. No se ha asignado una licencia a la obra original del autor. Las dependencias conservan sus [licencias](runtime/licenses/) y [avisos](THIRD_PARTY_NOTICES.md).
