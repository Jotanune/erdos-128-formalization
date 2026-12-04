# Pisos del coste de cada corte en las tres cotas

Para todo grafo finito simple sin triángulos, cualquier ponderación real no negativa de masa uno y cualquier corte Z, si β≥B se tiene i(Z)>C. No se restringe la densidad del grafo, no se presupone que Z minimice el coste y se admiten pesos cero. La prueba física completa, incluyendo la obtención de σ≥0, está verificada en Lean 4.21.0.

| B | C | Techo para μ dentro de la contradicción |
|---|---|---|
| 2397/100000 = 0,02397 | 1996249/50000000 = 0,03992498 | 101/1000 |
| 239/10000 = 0,0239 | 198749/5000000 = 0,0397498 | 63/625 |
| 19/800 = 0,02375 | 196871/5000000 = 0,0393742 | 1003/10000 |

Supongamos que un corte cuesta a lo sumo C. Orientamos su lado menor X, escribimos y=1−x, j=energía(Y), u=energía(X). El caso x=1/2 se excluye por la mejor orilla y el caso x<1/3 por la compra proporcional dentro de Y. La restauración certificada de la orilla menor da j≤C+ψ(x)−B, además de j≤C. En cada uno de los tres casos, para 1/3≤x<1/2, estas dos desigualdades dan j≤M(1−x)² con el M de la tabla. El cálculo usa j≤C antes del punto de ruptura racional de cada módulo y la otra cota después. A la izquierda de 3/8 se comprueba una cuadrática con tres coeficientes de Bernstein positivos. A su derecha se completa un cuadrado. [Prueba física independiente de los parámetros](AllCutFloor.lean)

Así μ=j/y²≤M. El discriminante físico en la rama de sitio d≤q es estrictamente negativo porque N(M)<0 y N es creciente hasta M, siendo N(z)=−(3+16B)z²+(1+12B)z−4B. El lema de compras en la orilla mayor implica σ≥0 y por tanto By≤xj. Combinar esa desigualdad con la restauración da B≤x(C+ψ(x)). Para cada C de la tabla la cúbica satisface exactamente x(C+ψ(x))<B en toda la banda. En el lado x≥3/8, poniendo u=x−2/5, su déficit tiene el piso (27/80)u²+(1/25−C)u+B−(2/5)(C+1/50). El mínimo de la cuadrática es estrictamente positivo. [0,02397](Floor2397.lean) · [0,0239](Floor2390.lean) · [0,02375](Floor2375.lean) · [Fracciones](uniform_floor_numeric.json)

La cota 0,0394 para B=0,02375 excede lo que demuestran estas dos energías por sí solas. El perfil escalar x=2/5, i=3939/100000, j=3563/100000 verifica 4By²≤j, By≤xj y j≤i+ψ(x)−B. Se tiene i<0,0394. Es un testigo de la insuficiencia del paso escalar, sin afirmación de realizabilidad como grafo. Cada nuevo piso permite sustituir de forma rigurosa el coeficiente constante −2/25 en cut_R por −2C, y el suelo 1/25 en los cortes marcados por C. Las colas de densidad a umbrales inferiores al teorema del corte barato necesitan una justificación adicional si se quieren usar para acotar la banda.
