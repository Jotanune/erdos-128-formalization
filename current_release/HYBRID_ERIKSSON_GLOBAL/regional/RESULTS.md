# Qué información añade un corte físico fijo

El archivo de la cuarta ronda deja 3.208 hojas en 16 orígenes para $b=489/20000$. La reconstrucción parte de la geometría de R2, verifica la pertenencia de las hojas a la caja de origen, repite los 17 duales racionales y coteja sus huellas con R4. La lista de hojas históricas de categoría C está vacía. [Geometría por identificador](frontier.json) · [Recibo de entrada](baseline.json)

| Origen | Hojas | Origen | Hojas | Origen | Hojas | Origen | Hojas |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 7 | 2 | 44 | 142 | 71 | 466 | 77 | 26 |
| 14 | 449 | 46 | 62 | 72 | 115 | 78 | 170 |
| 42 | 76 | 64 | 164 | 73 | 281 | 79 | 47 |
| 43 | 797 | 65 | 153 | 76 | 256 | 82 | 2 |

Para cada caja, con $x<1/2$ y $L=C/[x(1-x)]$, se intersecta el intervalo de $2(i+x(1-x)L)$ con $[151/500,3197/10000]$. La menor cota inferior resultante es aproximadamente 0,305886780 y el mayor extremo superior es 0,3197. El régimen de densidad próximo a 0,293 importa para el problema global. Queda fuera de esta frontera concreta. [Extremos racionales por origen](summary.json)

## Restricciones a orden seis

Sea $A$ un patrón inducido y coloreado sobre $t$ muestras y sea $x$ la masa de una orilla de un único corte. Con $p+q+t\le6$, la ley física satisface

$$P(A)(x-a)^p(b_x-x)^q\ge0,\qquad a\le x\le b_x.$$

Se linealiza expandiendo el polinomio. Cada $P(A)x^k$ se mide mediante $k$ muestras libres adicionales, sin condicionar aristas entre ellas y el patrón. Por ello la desigualdad sigue siendo válida al promediar cortes cuyas masas estén todas en el intervalo. La identidad $P(A\cap X_{t+1})=xP(A)$ exige una sola masa común. Cuatro muestras bastan para imponer la varianza de caja sobre cada uno de sus patrones. Las dos desigualdades lineales de extremo con cinco sitios ya figuraban en R3. [Tablas](tables.py) · [Combinaciones racionales](catalog.py) · [Identidades en Lean](CutMoments.lean)

En dos raíces no adyacentes se aplicó la partición de Eriksson a siete elecciones binarias contenidas en la unión de sus vecindades. Cada elección es bipartita, al poder tomar una vecindad y el resto de la otra como lados independientes. Se conservaron los cuatro colores ordenados de las raíces. El catálogo inicial tiene 560 filas de partición, 413 de intervalo y 108 compras físicas sobre firmas de un matching. Las tablas se calcularon sobre las 720 permutaciones de cada tipo. Se cotejaron con el sumatorio iid directo y con el mínimo verdadero de la mitad en seis grafos bajo dos sistemas de pesos. El residuo de las identidades fue cero. [Control físico](gate.json) · [Catálogo](tables.json)

## Exclusión del adversario

Los 30 archivos archivados contienen 25 vectores coloreados distintos. Cada archivo infringe entre 4 y 8 filas de partición y entre 73 y 115 filas de intervalo. Las 108 compras sobre firmas examinadas pasan en los 30. En el origen 43 la fila de dos raíces de colores distintos, corona igual a la unión de las vecindades y parámetros $(\delta,\kappa,\lambda)=(1/2,0,1/10)$, tiene esperanza $-196163084429639053/900000000000036000000$. La desigualdad de intervalo del patrón de cuatro sitios 49 con $p=q=1$ da $-854985013687291/320000000000012800000$. Ambas contradicen la realización física de esa marginal bajo las hipótesis de la caja. [Valores exactos por archivo](adversaries.json)

Otra prueba compara $P(A\cap X)/P(A)$ sobre los 212 patrones de cinco sitios. En la marginal citada, la diferencia entre el mayor y el menor es $98298909633951593188/14745321704140986796775$. Todos satisfacen los dos límites de la caja, aunque dos de ellos requieren masas distintas. Separar el intervalo en el punto medio de esas dos razones excluye el vector en ambos hijos. Es una obstrucción a la realización de ese vector por un solo corte. La proyección selectiva que permite desintegrar la masa de un séptimo color en el intervalo tampoco produjo un separador adicional en las 30 entradas. [Desintegración](disintegrate.py) · [Resultados](disintegrations.json)

## ¿Se excluye un dominio entero?

Se ejecutó el SDP marcado original con las nuevas filas en cinco dominios de la configuración D y seis de E. Clarabel devolvió errores numéricos. Los candidatos duales redondeados tuvieron techos positivos. Una segunda prueba de seis dominios comparte simultáneamente las 38 probabilidades de tipos incoloros entre 1.031 tipos coloreados de orden seis y los 410 tipos de orden ocho. La densidad y sus 38 condicionamientos por suceso se calculan para cada caja. Se retuvieron por separado las once contribuciones SOS y de particiones del certificado de Eriksson. [Motor marcado](solve.py) · [Programa conjunto y criterio racional de aceptación](joint.py) · [Proyección independiente](../audit/bridge_REPORT.md)

La prueba conjunta buscó dos cotas por columna, una en cada espacio de tipos. Un vector libre sobre las 38 coordenadas se resta en un espacio y se suma en el otro. La igualdad de proyección cancela su esperanza. La suma de los dos máximos debe ser estrictamente negativa para excluir la caja. En los seis ensayos acotados ningún resultado superó este control. El mejor techo flotante de esta serie fue del orden de $10^{-10}$. Su signo y el residuo del optimizador importan. [Ejemplo del origen 43](joint_43.json)

Un barrido adicional comprobó si duales antiguos que no cerraban una caja gruesa podían transferirse a sus hojas. Las dos partes examinaron los 76 grupos con sus 3.208 hojas. Se priorizaron 172 hojas para repetir la contracción racional y probar subdivisiones adaptativas hasta tres niveles. No se verificaron hojas completas adicionales. Los tiempos de espera y los candidatos con techo positivo dejan el dominio abierto. [Barrido 1](retarget_0.json) · [Barrido 2](retarget_1.json) · [Refinamientos](refine.json) · [Estadísticas de ejecución](metrics.out)

## Exclusión uniforme en torno a las leyes adversarias

Para una fila racional con coeficientes $c_i$, esperanza $v<0$ en el testigo y oscilación $s=\max_i c_i-\min_i c_i>0$, toda ley a distancia de variación total $\le -v/(2s)$ tiene esperanza $\le v/2<0$. Basta restar el punto medio de los coeficientes y aplicar la desigualdad triangular a las diferencias de masas, que suman cero. Cuando una fila del puente sólo vale en una banda parcial, se reduce además el radio usando que la densidad de un tipo de seis sitios varía de 0 a $3/5$. Así la banda sigue conteniendo toda ley física considerada dentro del dominio original.

Los 30 radios comprobados van de aproximadamente 0,00011320658 a 0,00031971946. Para el origen 43 se excluye la bola cerrada de radio $196163084429639053/859559800000034382392$, aproximadamente 0,00022821342. En 16 archivos fue mayor el radio que aporta el puente y en 14 el de las filas coloreadas. Se excluyen vecindades de leyes para las cajas correspondientes. La masa de probabilidad que pueda quedar fuera de esas vecindades mantiene abierta la obligación de cobertura. [Radios racionales](neighborhoods.json) · [Segundo cálculo](check_tv.py) · [Recibo](tv_receipt.json) · [Lema formal de variación total](Variation.lean)

El programa conjunto de orden seis/ocho se intensificó con las 1.473 filas de productos de grados en una hoja del origen 7 y en el origen 43. Ambos ensayos alcanzaron el límite de tiempo de su último LP sin un certificado racional negativo. [Hoja de 7](deep_leaf7_0.json) · [Origen 43](deep_43.json)
