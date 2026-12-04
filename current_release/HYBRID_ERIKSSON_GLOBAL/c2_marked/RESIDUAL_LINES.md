# Coste del corte en el antivecindario según su densidad

Sea R el antivecindario común de una arista, r su masa, e su energía y, cuando r>0, z=2e/r². Normalizamos los pesos de R a uno. Una bipartición aleatoria da coste interno medio z/4. Un corte formado por una vecindad independiente y su complemento, con la raíz muestreada según el peso, corta en promedio la esperanza del cuadrado del grado, al menos z². El coste mínimo de R, dividido por r², es por tanto a lo sumo z/2−z². El teorema 1.2 de Balogh, Clemen y Lidický da además 2/47 en todo el rango y 1/25 en las dos colas. [Fuente original](https://arxiv.org/abs/2103.14179)

La recta creciente por (4/25,1/25) y (1243/5000,2/47) domina z/4 hasta 4/25, el valor 1/25 hasta 1243/5000 y 2/47 después. La recta decreciente por (3197/10000,2/47) y (2/5,1/25) domina 2/47 en su primera región, 1/25 en la segunda y z/2−z² desde 2/5. La cota universal 2/47 trata directamente ambos extremos de las colas. Estas dos rectas son válidas por separado. Con cualquiera de ellas, \(a+dz\), y un piso físico I para todos los cortes del grafo, orientar al azar el corte óptimo de R frente a las dos vecindades de los extremos da
\[
 P-C_{AB}-e+2a r^2+4d e-2I\ \ge 0.
\]
Si r=0 también e=0. Multiplicar por un cuadrado de banderas con dos raíces conserva su signo. La prueba barata evalúa las matrices diez por diez y racionaliza los autovectores negativos antes de repetir una optimización. Se compara cada precio con el precio plano 2/47 sobre la misma dirección, en particular en la cola alta de 0,0239. [Filas planas anteriores](../c2_global/RESULTS.md)
