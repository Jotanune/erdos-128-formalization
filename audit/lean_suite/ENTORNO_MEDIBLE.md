# Entorno medible de Lean 4.21.0

El recibo [measure_environment.json](../build/measure_environment.json) identifica la revisión completa de Mathlib, las ocho revisiones fijadas por Lake, las nueve raíces solicitadas, los inventarios transitivos y las seis pruebas de compatibilidad. La revisión de Mathlib es `308445d7985027f538e281e18df29ca16ede2ba3`. El ejecutable de Lean es 4.21.0, revisión `6741444a63ee`.

La búsqueda de dependencias da 2.367 módulos. La preparación recuperó 370 archivos de la caché oficial de Mathlib y contrastó los otros 1.997 objetos con la biblioteca histórica byte por byte. La imagen suplementaria se monta en modo de solo lectura sobre la biblioteca original mediante un espacio de montajes privado de WSL. Su SHA-256 es `be5047ab4ffa3f496130c7a83331680d615135d373ad565b538ea3a969479013`. Los archivos intermedios se guardan bajo `build/measure_env` y en `/home/jnune/arxiv_suite_v2_measure_4_21_0`.

## Reproducción desde la raíz de la suite

En PowerShell, para una importación de prueba con la imagen ya preparada:

```powershell
$env:OMP_NUM_THREADS = '1'
$env:OPENBLAS_NUM_THREADS = '1'
$env:MKL_NUM_THREADS = '1'
python -B lean_suite/compile.py Rigidity_Fubini
python -B tools/measure_compatibility.py
```

La primera orden de Python comprueba una deducción por Fubini con la integral de Bochner y recoge la salida de `#print axioms`. La segunda importa los 94 módulos históricos junto con las nueve raíces de teoría de la medida. Cada invocación usa un solo hilo y tiene un límite de 60 segundos. Repetir las mediciones de tiempo cambia los recibos de ejecución.

Para reconstruir la imagen desde las fuentes históricas y los servidores oficiales, después de fijar las mismas variables:

```powershell
python -B tools/measure_dependencies.py prepare hash download
wsl -d Ubuntu-24.04 --user root --cd /mnt/d/Proyectos/Mates/Erdos128/arxiv_suite_v2 --exec unshare --mount --propagation private bash tools/extract_measure.sh
```

La extensión de separabilidad añade los tres objetos oficiales `SetSemiring`, `SetAlgebra` y `Measure.SeparableMeasure` a una segunda imagen de solo lectura. El verificador coteja sus fuentes con los objetos Git fijados, comprueba los hashes de los archivos descargados y descomprimidos y la clausura transitiva de sus importaciones. El módulo de separación de filas usa esta ampliación. [Recibo de los tres objetos](../build/measure_separability/receipt.json) · [Prueba de separación](Rigidity_SeparatedRows.lean).

La extracción coteja los SHA-256 individuales y el contenido de cada objeto histórico. [El inventario de archivos](../build/measure_env/archive-receipts.json) distingue los recuperados localmente de los descargados. [El recibo de compilación](receipts/Rigidity_Fubini.json) incluye el hash del código, el del objeto, el tiempo y los axiomas de cada declaración comprobada.

