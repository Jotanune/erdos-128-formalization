# Extensión de la frontera coloreada de seis sitios a ocho sitios sin color

**Las 30 marginales racionales archivadas se separan.** Para 16 hay una fila de 38 coordenadas válida sobre todo el intervalo de densidad de su caso. Para las otras 14 hay una fila válida sobre un subintervalo de anchura positiva que contiene la densidad exacta de la marginal. En el complemento de ese subintervalo, su propia densidad excluye la marginal. La menor holgura de separación en valor absoluto es superior a $10^{-5}$. Esta ejecución no excluyó ninguna hoja completa. [Filas exportables](bridge_rows.json) · [Recibo por testigo](bridge_receipt.json)

## Hipótesis y muestreo

Fijar un grafo simple libre de triángulos con pesos no negativos de suma uno, un corte de ese grafo y ocho sitios iid. Se trabaja bajo $\beta\ge489/20000$ y la banda de frontera $151/500\le\rho\le3197/10000$, en densidad **dirigida**. Las cotas más ajustadas de cada caja se deducen de $\rho=2(i+C)$, $C=x(1-x)L$, las caras de R3 y, donde procede, el intervalo adicional de $C$ de las bisecciones de R4. Se respeta $x\le4339/10000<1/2$, donde $x(1-x)$ es creciente. La instancia de origen 70 se incluye para auditar el testigo histórico presente en el conjunto de 30. El inventario vigente mantiene 16 orígenes.

Sea $q_h$ la probabilidad del tipo sin color de ocho sitios $h$. Para cada tipo sin color de seis sitios $t$, la tabla $B_{th}$ cuenta las eliminaciones de dos posiciones en $h$ que dejan $t$, divididas por 28. La tabla $J_{th}$ añade el requisito de que las dos posiciones eliminadas sean adyacentes. Ambas se calculan sobre posiciones distintas de la muestra. Los vértices del grafo original se muestrean con reemplazo. La proyección de la ley física tiene $p=Bq$. La independencia de las dos posiciones nuevas da exactamente $(Jq)_t=\rho p_t$, incluso si hay un átomo vértice compartido como valor entre dos extracciones independientes. Por tanto, para $\rho\in[l,u]$, son necesarias las 76 desigualdades $(J-lB)q\ge0$ y $(uB-J)q\ge0$. Condicionar a una arista que une los dos grupos de muestras sí rompería ese paso.

Se obtuvo también la aplicación de los 1.031 tipos coloreados de seis sitios a los 38 tipos sin color. Para cada testigo, primero se suman los numeradores de las 5.927 refinaciones según su propietario coloreado y a continuación se olvidan los colores. La densidad exacta de la marginal es $\rho_p=\sum_t e(t)p_t/15$. [Tablas y orden de ambos catálogos](bridge_tables.json) · [30 proyecciones exactas y dominios](bridge_adversaries.json)

## Desigualdades racionales verificadas

Sean $g_j(h)$ los coeficientes del catálogo de filas válidas de orden ocho. El catálogo incluye las 76 cotas condicionales de densidad y once sumandos del funcional de Eriksson reforzado al umbral y tope regional de esta investigación. Las cuatro sumas de Gram ordinarias y los bloques físicos enraizados son cada uno no negativos en esperanza. Esto permite variar sus multiplicadores en forma independiente. La suma con los multiplicadores archivados también se ensayó como una sola restricción. [Construcción y partición del catálogo](../global/audit_columns.py) · [Auditoría de las hipótesis físicas](AUDIT.md)

Para cada testigo se buscaron $y_t$ y $\lambda_j\ge0$ con $\sum_t y_tB_{th}\ge\sum_j\lambda_jg_j(h)$ sobre cada uno de los 410 tipos y $\sum_ty_tp_t<0$. Después de redondear a racionales se corrige $y$ mediante una constante común. La corrección necesaria se obtiene tomando el máximo exacto de los 410 defectos, pues cada columna de $B$ suma 1. Multiplicar por $q_h\ge0$ y sumar demuestra $\sum_ty_t(Bq)_t\ge0$ para toda ley física de la banda. En particular, el testigo que tiene valor negativo carece de extensión admisible. El verificador independiente reconstruye ambas proyecciones mediante otra canonización de grafos por grupos de grados y comprueba las 12.300 desigualdades de columna en aritmética exacta. La implicación lineal general se implementa en Lean. [Verificador](bridge_verify.py) · [Lema formal](bridge_lift.lean) · [Salida del kernel](bridge_lean.log)

| Catálogo y dominio de búsqueda | Separaciones racionales obtenidas |
|---|---:|
| Proyección $B$ y no negatividad | 0/30 |
| Añadir la banda por cada uno de los 38 sucesos | 0/30 |
| Añadir el funcional regional completo con multiplicadores fijos | 0/30 |
| Permitir multiplicadores individuales para los once sumandos | 16/30, en todo el intervalo de cada caso |
| Centrar la densidad en $\rho_p$ para los 14 restantes y ensanchar el intervalo | 14/14, en una vecindad exacta de $\rho_p$ |

En la fase de ensanchamiento, si $\lambda_t^l,\lambda_t^u$ son los multiplicadores de los dos controles de densidad, ampliar ambos límites a distancia $\varepsilon$ empeora el defecto de columna en a lo sumo $\varepsilon\max_t(\lambda_t^l+\lambda_t^u)$. Este control da un intervalo racional inicial. Se repite después la verificación completa con los dos extremos finales. El menor ancho positivo certificado es aproximadamente $8,1342\cdot10^{-5}$. Los ceros de la tabla indican que esta búsqueda no produjo un certificado de separación con esos catálogos. [Descubrimiento](bridge_lp.py) · [Ensanchamiento](bridge_widen.py) · [Resultados intermedios](bridge_separators.json)

## Aplicación a hojas

Para aplicar una fila a un tipo coloreado $i$, usar el valor $y_{\pi(i)}$ de su imagen sin color en el archivo de tablas. Son necesarias las restricciones de dominio de esa fila. Cuando el intervalo objetivo rebasa el dominio hay que dividir la densidad o emplear otra fila válida en el dominio completo. La exclusión de una ley que ya viola otras pruebas de R3/R4 sirve para probar el acoplamiento de ambos órdenes. El recuento de hojas requiere una contradicción uniforme sobre todas sus leyes.

Se realizaron 63 pruebas de intervalos de densidad mediante un árbol binario de profundidad cinco que cubre $[151/500,3197/10000]$. Se permitió reponderar los once sumandos y las 76 restricciones del intervalo, sin fijar una marginal. Se obtuvieron cero intervalos cerrados por esta búsqueda. La prueba conjunta que añade la geometría coloreada de cada hoja es un cálculo distinto. [Barrido de densidades](bridge_density.json)

