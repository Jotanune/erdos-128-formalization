# Dos orientaciones en el antivecindario común

Sea un grafo finito simple libre de triángulos con pesos reales no negativos de masa uno. Escribimos P para su energía, sumando cada arista una vez. Para cualquier arista uv, X=N(u) e Y=N(v) son independientes y disjuntos. El resto R tiene masa r y energía e. Sea C_XY la energía entre X e Y. Si I es una cota inferior del coste de todo corte del grafo original, entonces para cada par (a,d) de la tabla se cumple

    P − C_XY − e + 2a r² + 4d e − 2I ≥ 0.

| Fuente del mayorante del coste en R | a | d |
|---|---:|---:|
| Cola inferior, corte equiprobable y cota global | 18421/520525 | 600/20821 |
| Cola superior, corte de una vecindad y cota global | 49741/943525 | −1200/37741 |
| Cola inferior con dilución por un vértice aislado | 443/12275 | 12/491 |

Al elegir un corte mínimo del subgrafo residual, las dos maneras de orientarlo respecto a X e Y producen costes cuya suma es 2c(R)+P−C_XY−e. Cada arista de R que está dentro de una orilla cuenta dos veces. Las aristas de R hacia X o Y cuentan una vez y las aristas entre X e Y cuentan cero veces. Para r=0 también e=c(R)=0 y la afirmación permanece válida.

Si r>0, normalícense los pesos de R, sea z=2e/r² y sea c=c(R)/r². El corte proporcional por mitades y su purificación dan c≤z/4. Para una raíz t muestreada según los pesos normalizados, N(t) es independiente. El coste del corte de N(t) es la energía total menos la energía incidente en N(t). Al promediar el último término queda la media de los grados al cuadrado. Así c≤z/2−E[D²]≤z/2−z². El Teorema 1.2(a) da c≤2/47. Las cláusulas (b,c) dan c≤1/25 para z≤1243/5000 o z≥3197/10000. La transferencia finita ponderada incluye ambas igualdades mediante blow-up y continuidad. [Balogh–Clemen–Lidický, Teorema 1.2](https://arxiv.org/html/2103.14179).

El primer mayorante interpola (4/25,1/25) y (1243/5000,2/47). Su pendiente es inferior a 1/4. El segundo interpola (3197/10000,2/47) y (2/5,1/25). A la derecha de 2/5, la parábola z/2−z² decrece más deprisa que esa recta. Estas comparaciones dan mayorantes en todo el dominio, aunque cada extremo se obtenga mediante un teorema diferente.

La tercera fila usa un vértice aislado nuevo. Si z≥1243/5000, multiplicamos los pesos anteriores por t=√((1243/5000)/z) y asignamos al aislado el peso 1−t. El nuevo grafo tiene densidad exactamente 1243/5000. Su corte de coste ≤1/25 restringe a un corte original de coste ≤1/(25t²)=200z/1243. Esta recta alcanza 2/47 en z=1243/4700. La cuerda desde (4/25,1/25) hasta ese nuevo punto es la tercera fila. Basta comparar por tramos con z/4, 1/25, 200z/1243 y 2/47. Cerca de z=3/10, la versión con varianza mejora estrictamente 2/47 si Var(D)>41/2350. Las cinco cotas escalares admiten conjuntamente el punto (z,c,Var)=(3/10,2/47,0), que sólo describe una limitación de esas cotas.

## Evidencia

Los módulos ResidueCuts, ResidueEnvelope, ResidueOrient, ResidueDilution y ResidueImproved compilan con Lean 4.21.0 a un hilo y un tope de 57 s por módulo. Las únicas entradas bibliográficas son las tres cláusulas impresas del Teorema 1.2. El último enunciado cuantifica sobre el grafo, la arista, los pesos y el piso de corte. El verificador independiente por enumeración calcula el mínimo entre todos los cortes mediante energías enteras y comprueba las tres filas por separado, con Fracciones exactas, sobre 200 aristas con sus dos elecciones de pesos. Incluye C5, Petersen, Clebsch, Wagner, Grötzsch, C7 y K2. Los hashes, las holguras mínimas y el número de casos de masa cero figuran en [el recibo](residue_rows_FREEZE.json).

## Ferudun

Al 4 de diciembre de 2026 sigue disponible una sola revisión de arXiv y su manifiesto de 13 hashes verifica. La copia del autor reproduce byte a byte los 16 ficheros de la distribución fuente. Los árboles completos de las dos ramas públicas contienen dos de las cinco dependencias históricas en main, prove_cert.py y flag_exact.py, con SHA-256 afa1d6ac81ebec39aca21bdd4834ca1875674b12bd0f4b3d8f5bcfae603011a3 y 22f6999b44b751d67fafccd03174b1bff1ff0a637fe60380865959d00439b26d. Faltan cp_cache.pkl, c5lift_cache.npz y horn_cert_state_it16.pkl y también cache_n9.pkl. La secuencia de etiquetas env,k del dual carece de la asignación combinatoria de cortes a índices. El generador público del procedimiento iterativo carga un conjunto previo de cortes y tablas, y genera nuevos cortes en función de optimizaciones numéricas; el log de otra ejecución hasta it13 ya informa 2639 s. Refabricar una cartera propia con otros índices requeriría su propio certificado. Los comprobadores de la presente carpeta usan exclusivamente BCL para los precios residuales. [Recibo estático](ferudun_static_recheck.json), [fuente arXiv](https://arxiv.org/src/2606.28041v1/anc), [repositorio fijado](https://github.com/AlperTheKing/ErdosProblems/tree/c888ed4a2fabfc84b561ce0276807ff6afb82c4d/bridge/flagsdp), [copia del autor](https://eulersolve.org/papers/arxiv-2606-28041/).
