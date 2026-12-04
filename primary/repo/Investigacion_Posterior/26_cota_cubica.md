# Una cota cúbica uniforme con cuota y baricentro exactos

**Teorema 26.1.** Para todo grafo finito sin triángulos, toda ponderación normalizada y todo \(q\in[0,1]\),
\[
                             M_q(H,a)\le q^3/3 .
\]
Para \(0<q\le1/2\) hay ejemplos con \(M_q=q^3/4\). En el corte de 25.1 se puede usar siempre el presupuesto \((y-1/2)^3/(3y)\), incluso si las vecindades elegidas tienen un déficit de transporte grande.

**Dos cuotas de referencia.** Los teoremas 1.1 y 1.6 de Balogh, Clemen y Lidický dan particiones equilibradas en dos o tres clases con suma de energías internas a lo sumo \(1/16\) y \(1/36\), respectivamente, en grafos sin pesos suficientemente grandes con la divisibilidad indicada. Para pesos racionales sustituir cada sitio por la cantidad correspondiente de gemelos, tomando un múltiplo común suficientemente grande. Las masas de las clases proyectadas tienen sus cuotas y cada energía se proyecta exactamente, pues las fibras son independientes y las aristas entre fibras son completas. Aproximar los pesos reales por racionales y tomar un límite de las dos o tres columnas de la partición. Elegir una columna uniformemente da \(M_{1/2}\le1/32\) y \(M_{1/3}\le1/108\). Fuente primaria: https://lidicky.name/pub/10problems.pdf .

**Extracción de bloques.** Para \(q>0\), mientras quede masa \(m\ge2q\) y alguna vecindad del residual pese al menos \(q\), extraer \(q\) de esa vecindad. Los bloques extraídos son independientes; se puede dividir la capacidad de un sitio entre un bloque y el resto. Elegir cada bloque con probabilidad \(q\) y el residual con probabilidad \(m\). En un bloque seleccionado tomar toda su masa. En el residual normalizado construir una ley centrada de cuota \(t=q/m\) y multiplicar su perfil por \(m\). La cuota total por realización es \(q\) y el baricentro es \(qa\), también en sitios divididos. La contribución energética media es sólo la del residual, multiplicada por \(m^3\). Basta obtener allí \(M_t\le t^3/3\). El residual tiene \(t\ge1/2\) o grado máximo normalizado a lo sumo \(t\).

**Cuotas mayores.** Para \(1/2\le t\le1\), partir de la ley de mitades, escalarla a cuota \(1-t\) y tomar su complemento. Por el baricentro exacto y Mantel ponderado, con \(\mu=E(a)\le1/4\),
\[
             M_t\le(2t-1)\mu+(1-t)^2/8\le(t^2+2t-1)/8 .
\]
Para esta última cota basta \(8t^3-3t^2-6t+3\ge0\). En los tres intervalos separados por \(5/8,3/4\), sus coeficientes cúbicos de Bernstein son respectivamente \((1/4,1/8,3/64,1/32)\), \((1/32,1/64,1/16,3/16)\) y \((3/16,7/16,1,2)\). Para \(3/8\le t\le1/2\) basta escalar la ley de mitades: \(M_t\le t^2/8\le t^3/3\).

**Cuotas intermedias.** Para \(1/4\le t\le1/3\), escalar la ley de tercios da \(M_t\le t^2/12\le t^3/3\). Para \(1/3\le t\le3/8\), mezclar cada perfil de esa ley con la capacidad entera hasta alcanzar \(t\). El coeficiente que conserva el perfil inicial es \(3(1-t)/2\). La identidad para la energía de una ley centrada da
\[
 M_t \le \mu\{t^2-(1-t)^2/4\}+(1-t)^2/48 .
\]
En este residual \(2\mu\le t\). Al sustituir y multiplicar la diferencia con \(t^3/3\) por 48 se obtiene \(-1+8t-13t^2-2t^3\), cuyos coeficientes de Bernstein en el intervalo son \((4/27,7/54,59/576,17/256)\).

**Cuotas pequeñas.** Sea \(0<t\le1/4\), con grados \(D_v\le t\), y sea \(\kappa=2\mu\). Si \(\kappa\le2t/3\) basta el perfil constante \(ta\). En otro caso, en el espacio \(L^2(a)\) sea \(A\) el operador de adyacencia, \(J\) la proyección sobre constantes y \(K=(I-J)A(I-J)\). Para una raíz \(v\) de ley \(a\), tomar la fracción
\[
               t+\frac35 K(v,x),\qquad K(v,x)=A(v,x)-D_v-D_x+\kappa .
\]
La fila y la columna tienen media \(t\). Las fracciones están entre cero y uno, pues \(t-(3/5)(2t-\kappa)\ge0\) y \(t+(3/5)(1+\kappa)\le1\). Su coste medio es \(\{t^2\kappa+(9/25)\operatorname{tr} K^3\}/2\), por simetría y \(\operatorname{tr}(AK^2)=\operatorname{tr}K^3\). Separar la dirección constante en \(A\), con bloque escalar \(\kappa\), bloque fuera de diagonal \(b=D-\kappa\) y compresión \(K\). Como \(\operatorname{tr} A^3=0\),
\[
  \operatorname{tr}K^3=-\kappa^3-3\kappa\|b\|^2-3\langle b,Kb\rangle
        \le-\kappa^3+3\kappa(t-\kappa)^2 .
\]
En efecto, \(\|A\|_{2\to2}\le t\) por la cota de filas y simetría, y \(\operatorname{Var}(D)\le\kappa(t-\kappa)\). Poner \(x=\kappa/t\). La diferencia entre \(1/3\) y el techo normalizado por \(t^3\), multiplicada por 150, es al menos \(50-156x+162x^2-54x^3\). Los coeficientes de Bernstein en \([2/3,1]\) son \((2,2/3,4/3,2)\). Queda demostrada la cota.

**Ejemplo inferior.** En una arista con masas \(a=q/2\) y \(1-a\), sea \(X\) la cantidad tomada del primer sitio. El coste es \(X(q-X)\ge X(q-a)\) y la media de \(X\) debe ser \(qa\). Elegir \(X=a\) con probabilidad \(q\), y cero el resto del tiempo, es factible para \(q\le1/2\) y da igualdad con \(q^3/4\). El exponente cúbico es óptimo. La constante óptima general en ese intervalo queda entre \(1/4\) y \(1/3\). ∎
