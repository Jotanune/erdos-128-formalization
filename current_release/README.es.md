# Cota actual para el problema 128 de Erdős — 4 de diciembre de 2026

**Javier Núñez Gallego-Albertos**

La cota actual asistida por ordenador es **β(G,w) < 477/20000 = 0,02385** para todo grafo finito simple libre de triángulos y pesos reales no negativos de suma uno. Cada arista se cuenta una vez; una mitad física tiene masa 1/2 y está comprendida entre cero y los pesos dados. La conjetura de **1/50 sigue abierta**.

Esta entrega reúne la [demostración en español](papers/es/bound_477_20000_es.pdf), su [versión inglesa](papers/en/bound_477_20000_en.pdf), los certificados y el expediente de dependencias. La [cobertura congelada](HYBRID_ERIKSSON_GLOBAL/ENTREGA_489/cases_477d20000/FREEZE.json) consta de **32 intervalos cerrados**, **33 programas** y **13.530 precios racionales negativos** sobre 410 tipos. En un intervalo se usan dos casos complementarios. Hay 13.039 apariciones de filas activas: no deben confundirse con los precios finales.

La [demostración universal escrita](HYBRID_ERIKSSON_GLOBAL/ENTREGA_489/RESULTADO_MUNDIAL_477d20000.md), las [hipótesis por familias](HYBRID_ERIKSSON_GLOBAL/ENTREGA_489/DEPENDENCIAS_477.md) y la [auditoría de los dos cuartetos](HYBRID_ERIKSSON_GLOBAL/margin/closure489/S4P_AND_BRANCH477.md) se conservan con sus fuentes y recibos.

## Alcance de la comprobación

El nuevo comprobador autentica los 189 archivos congelados y verifica todos los signos racionales, multiplicadores positivos, extremos, direcciones de las ramas y datos concretos de Lean. Compara los precios del productor con los recibos archivados de otro contador. No reconstruye desde cero cada coeficiente físico; las derivaciones escritas y las auditorías específicas de esas familias se conservan con su alcance original.

Los 33 módulos de signos se compilaron con **Lean 4.21.0**, con axiomas `[propext, Quot.sound]`. Se han vuelto a comprobar los hashes de sus fuentes y objetos existentes. **Sigue pendiente la conexión íntegra en Lean del grafo a todas las filas de la prueba de 477/20000.** No se afirma una nueva recompilación completa de los 33 módulos: un intento local alcanzó el límite de 60 segundos por módulo. Esto no sustituye ni invalida la comprobación racional exacta.

La cota anterior **49/2000 − 2⁻⁷⁰⁰⁰⁰⁰⁰** conserva su cadena formal completa con las entradas publicadas de cortes explícitas. Un corolario formal archivado mejora ese margen a **2⁻⁴⁰**. Estas pruebas formales se distinguen de la nueva cota, más fuerte y asistida por certificados. No se afirma validación especializada externa ni revisión por pares.

## Reproducción

```sh
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
python3 tools/verify_current_bound.py --report current-check.json
```

Este comprobador solo utiliza la biblioteca estándar de Python; no ejecuta solvers, NumPy ni archivos pickle. El programa separado `tools/replay_signs.py` recibe un ejecutable de Lean 4.21.0 y, opcionalmente, su directorio compatible de objetos de la biblioteca estándar. Usa un hilo y un límite de 60 segundos por módulo. Aunque pasara, solo probaría los signos de las tablas, no el puente analítico completo. La entrega anterior incluye el entorno fijado; estas instancias importan Std y no exigen recompilar Mathlib.

Los scripts originales se conservan como evidencia histórica. Algunos contienen rutas locales, órdenes de solvers o configuraciones antiguas de hilos; no son el punto de entrada portátil recomendado. El comprobador anterior es el procedimiento admitido de esta entrega. La reconstrucción independiente de todos los coeficientes físicos es una tarea distinta de la comprobación de tablas y no se presenta como una nueva auditoría completa ya ejecutada.

El [registro de resultados](CURRENT_RESULTS.md) separa enunciados aceptados, componentes formales, ensayos y obligaciones abiertas. Los umbrales exploratorios menores no se anuncian como teoremas. Los ocho PDF y cuatro paquetes arXiv anteriores se preservan sin alterar sus bytes; la nota bilingüe actualiza sus afirmaciones fechadas sobre la cota universal y la antigua frontera. Las 2.537 fuentes formales y 7.329 declaraciones nuevas se refieren a aquella suite, no a otros tantos teoremas originales independientes ni a una prueba completa en Lean de 477/20000.

Se atribuyen a Lluis Eriksson la construcción y el contador reutilizados de su [repositorio MIT](https://github.com/lluiseriksson/erdos128-matching-intersection), revisión `b4e09ef25b7f0998e0ae1c01c39f795f07902fdb`, conservando el aviso de licencia. Las estimaciones publicadas de Balogh–Clemen–Lidický se identifican donde se invocan. Se emplearon herramientas computacionales y asistencia de IA en exploración, código, pruebas y redacción; no sustituyen las verificaciones declaradas. El autor único es Javier Núñez Gallego-Albertos y no se asigna una licencia nueva a su trabajo original.

GitHub permanece privado por indicación del autor. Se conserva la restricción de acceso elegida para los archivos de Zenodo: publicar los metadatos no hace descargables los archivos restringidos. La cápsula anterior de 2,38 GB queda intacta y es distinta del paquete de la nueva cota.
