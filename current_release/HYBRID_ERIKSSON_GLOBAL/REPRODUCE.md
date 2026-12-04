# Reproducción en el entorno del proyecto

Desde la raíz de HYBRID_ERIKSSON_GLOBAL, los comandos siguientes usan el intérprete instalado, evitan cachés de Python en las fuentes y crean los temporales dentro del directorio de investigación. Las revisiones MIT de Eriksson se conservan en sources/first y sources/second. No se requiere instalar paquetes.

~~~powershell
$env:OMP_NUM_THREADS = '3'
$env:OPENBLAS_NUM_THREADS = '3'
$env:MKL_NUM_THREADS = '3'
$env:PYTHONDONTWRITEBYTECODE = '1'
$env:TMP = (Resolve-Path regional/tmp).Path
$env:TEMP = $env:TMP
$pythonProyecto = (Resolve-Path ../nexus_bound/.venv/Scripts/python.exe).Path
& $pythonProyecto -B verify_hybrid.py --full
~~~

El verificador integrado comprueba las huellas históricas, las expectativas racionales de las 30 entradas, el umbral independiente del catálogo nativo y el certificado con los dos descuentos bipartitos adicionales. La opción de reproducción completa vuelve a ejecutar los dos verificadores de orden ocho y el verificador separado de las proyecciones. En cada certificado de orden ocho se exige el signo de las 410 columnas. Para persistir el nuevo recibo se puede añadir la opción de escritura. [Verificador integrado](verify_hybrid.py) · [Recibo de ejecución](receipt.json)

~~~powershell
& $pythonProyecto -B sources/second/verify/verify_zero_float.py global/cert_12387_500000.json
& $pythonProyecto -B global/verify_hybrid.py global/cert_hybrid_24773_1000000.json
& $pythonProyecto -B audit/bridge_verify.py
& $pythonProyecto -B regional/check_tv.py
& $pythonProyecto -B audit/global24773_verify.py
~~~

El módulo original acepta el certificado puramente nativo. El híbrido exige verificar además la positividad de dos cuárticas univariadas para legalizar los nuevos coeficientes. El verificador híbrido conserva el núcleo de enumeración de Eriksson y el formato de los factores de Gram. Un segundo recuento por permutaciones permite cotejar las familias de columnas y las matrices enraizadas. [Auditoría de las fuentes](audit/AUDIT.md) · [Cotejo por familias](global/kernel_crosscheck.json) · [Controles físicos](global/cross_24773_1000000.json)

Para reconstruir la frontera se ejecuta regional/replay.py. Para reconstruir las primitivas, las filas y los controles regionales, el orden es regional/tables.py, regional/gate.py y regional/catalog.py. El registro y la ablación enlazan las decisiones de los optimizadores y las pruebas exactas realizadas después. Reproducir la aceptación no necesita repetir la fase flotante. [Registro](RESEARCH_LOG.md) · [Ablación](ABLATION.md)

La compilación de los módulos propios utiliza Lean 4.21.0 del proyecto y la biblioteca local montada en sólo lectura. Desde PowerShell se puede repetir, por ejemplo, la prueba de variación total con el comando siguiente. El guion acepta también CutMoments y ResidualDichotomy y aplica 57 segundos de límite por módulo.

~~~powershell
wsl -d Ubuntu-24.04 -u root -- unshare -m --propagation private bash /mnt/d/Proyectos/Mates/Erdos128/HYBRID_ERIKSSON_GLOBAL/regional/compile.sh Variation
~~~

Los módulos de los otros frentes tienen recibos propios que identifican la versión, el alcance y las dependencias comprobadas. [Estructura](structural/lean_receipt.json) · [Lista finita de columnas](global/lean_receipt.json) · [Discriminante y ejemplo regional](audit/AUDIT.md)

