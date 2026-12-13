# Cómo revisar la cota para mitades dispersas

[English](QUICKSTART.md) · [Nueve artículos](v2/ARTICLES.md) · [Correspondencia con Lean](FORMAL_MAP.md)

**A · Lectura matemática.** Erdős pregunta si todo grafo sin triángulos de orden n contiene un conjunto de ⌊n/2⌋ vértices que induce a lo sumo n²/50 aristas. El [artículo principal](v2/documents/bound/es/bound_es.pdf) da una cota estricta de 23n²/1000 para n positivo. La conjetura sigue abierta. En [Final.lean](v2/formal/src/Bound23/Final.lean), original comienza en la línea 37. Se admiten pesos nulos. La suma cuenta cada arista dos veces y se divide por dos. Para el orden impar y el grafo vacío conviene comparar finite_strict y finite_weak en las líneas 45 y 51.

**B · Integridad.** Desde la raíz de una copia limpia con CPython 3.12 ejecuta `python -I -S -B v2/tools/verify.py`. Para revisar además la rama de mantenimiento, instala en un entorno virtual `python -m pip install -r maintenance/requirements.txt` y ejecuta `python maintenance/check.py` y `python maintenance/privacy.py`. Estos dos comandos requieren el historial de Git.

**C · Aritmética.** Sigue los pasos 2 y 3 de la [guía de reproducción](REPRODUCING.md) en esta copia. Restaura los tres suplementos publicados y ejecuta la comparación coordenada a coordenada con `--full --crosswalk` antes de repetir los cálculos independientes. Un signo correcto aún deja por justificar la desigualdad que representa en un grafo.

**D · Prueba formal.** Los pasos 4 y 5 reconstruyen la prueba en Linux con Lean 4.21.0 y la revisión fijada de Mathlib. Tras la compilación principal, [Lake](maintenance/lake/README.md) permite consultar el resultado. Revisa el [alcance de la evaluación compilada](VERIFICATION.md). El enunciado universal no toma como hipótesis externa un teorema de corte máximo.

Para una primera lectura técnica, sigue la prueba de weighted mediante Lanes.complete y paid. Contrasta esa vía con program_bound, que trata un intervalo por separado. Comprueba los extremos de los intervalos y la interpretación de cada fila en el grafo antes de examinar los signos finales. Después revisa el redondeo por separado. El [informe de reproducción](REPRODUCTION_REPORT.md) distingue las pruebas de esta revisión de las originales.

Para citar la edición publicada indica Javier Núñez Gallego-Albertos, título, idioma, versión 2.0.0 y [DOI de versión](https://doi.org/10.5281/zenodo.25121164). Las [fichas BibTeX](v2/articles.bib) corresponden al depósito. Identifica los cambios locales por separado mediante el commit.
