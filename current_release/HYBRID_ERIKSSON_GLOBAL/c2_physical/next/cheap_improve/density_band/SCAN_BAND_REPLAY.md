# Pisos del coste del corte en las bandas centrales

La tabla se refiere al coste sin ordenar \(i\) del corte de coste interno mínimo, en grafos simples finitos sin triángulos con pesos reales no negativos de suma uno y \(\beta\ge T\). La densidad \(\rho\) es dirigida. Cada entrada es un piso **estricto** de \(i\), con los dos extremos del intervalo de densidad incluidos.

| \(T\) | \([7/25,151/500]\) | \([151/500,49019/160000]\) | \([49019/160000,4973/16000]\) | \([4973/16000,50441/160000]\) |
|---|---:|---:|---:|---:|
| \(477/20000\) | \(201/5000\) | \(1/25\) | \(7991/200000\) | \(399/10000\) |
| \(119/5000\) | \(201/5000\) | \(1/25\) | \(793/20000\) | \(99/2500\) |
| \(19/800\) | \(1/25\) | \(497/12500\) | \(793/20000\) | \(99/2500\) |

En la subbanda \([151/500,243/800]\), la fila \(T=119/5000\) mejora a \(2001/50000\). En la prueba bilateral del sitio, el piso de la primera banda oriental de 119/5000 sube a 1/25. La primera celda de \(477/20000\) y las dos últimas de \(119/5000\) se deducen inmediatamente por monotonía en \(T\). El teorema es regional en \(\rho\). Para integrar un piso en una demostración global hay que excluir la rama \(i\) mayor que ese piso en la misma banda.

La guarda puntual de la compra anclada impone \(W(v)\le 1-c\) si \(d(v)\ge q\). El teorema y la comprobación en seis grafos están en [la prueba del sitio](ANCHORED_SITE.md). Las raíces de las compras viven en el mismo grafo. En cada losa del coste de corte se elimina primero la alternativa de signo negativo de \(\sigma\) sobre \((x,\mu)\), y después la alternativa positiva sobre \((x,f)\). Una hoja etiquetada como vacía contradice una condición necesaria en esa alternativa. Las restantes dan un corte cuyo coste esperado es estrictamente inferior al mínimo supuesto. Los dos verificadores usan mallas distintas y aritmética de fracciones. Los controles del precio inspeccionan 36 cortes de peso mínimo de seis grafos y 324 multiplicadores. Su menor holgura racional es \(2401/351000\). [Lemas físicos](PHYSICAL_SITE_PRICES.md) · [Control físico](site_physical_controls_v9.json) · [Cadenas y SHA-256](CENTRAL_BAND_CHAINS.json).

A \(119/5000\), el método de las dos proyecciones deja sin excluir un punto racional de la banda occidental con techo \(201/5000\), y otro de la primera banda oriental con techo \(1/25\). También deja dos puntos a \(477/20000\), uno en cada una de las bandas orientales exteriores a \(49019/160000\), cuando el techo de coste es \(1/25\). Los puntos se refieren a los verificadores v10, antes de añadir la guarda puntual. El signo negativo del margen se comprobó en las dos implementaciones incluso al fijar \(x,f\) exactamente. Eso identifica las limitaciones de estas estimaciones escalares y de sus nueve multiplicadores. La realizabilidad de los momentos en un grafo físico queda abierta. [Puntos exactos y márgenes](inconclusive_points.json).

La aplicabilidad de las compras hasta un techo de \(2/47\) se demuestra en [la prueba de dominio](ADMISSIBLE_CUT_RANGE.md). [Consistencia de recibos y dependencias](freeze_central.py).

