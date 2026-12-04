# B08 · Exclusión de la cola de densidad del núcleo central

Sea \(G\) finito, simple y libre de triángulos, con capacidades reales no negativas de suma uno. Use \(P=E(w)\), con cada arista no orientada contada una vez, y sea \(\beta\) el mínimo a cuota física \(1/2\). Sea \(i\) el coste interior mínimo de un corte. Suponga \(i>411/10000\) y que todo corte mínimo tiene lado menor de masa \(3/8<x<4339/10000\). Si \(P\le P_0=151/1000\), entonces \(\beta<T=489/20000\). La misma prueba numérica admite \(T_*=48899/2000000\) en esa región. El descenso regional entre ambos umbrales es \(1/2000000\).

La unión con la rama complementaria usa los mismos \(G,w,i,P\) y el mismo umbral de la obligación de entrada, \(T\). Por tricotomía, o \(P\le P_0\) y se aplica la presente implicación, o \(P>P_0\) y queda el mismo núcleo central, con esa desigualdad adicional. La frontera \(P=P_0\) pertenece a la primera rama. Esta partición cubre todos los candidatos del núcleo tras B07. [Obligación de entrada](../b07/obligation_core.json) · [Dictamen B07](../b07/audit.md) · [Contrato](contract_strategist.md)

## Reducción a momentos del mismo corte

Para capacidades cero, se puede suprimir esos sitios, pues los cortes se restringen y se extienden preservando masas y energías, y las mitades físicas se extienden por cero. Fije cualquier corte mínimo \(X,Y\) y escriba \(x=w(X)\), \(y=1-x\), \(j=E(w_Y)\), \(k=1/2-x\), \(q=k/y\), \(p=1/(2y)\) y \(h=x/y\). Use \(\pi=w_X/x\) y \(\nu=w_Y/y\). En \(Y\), \(d_v=\nu(N_Y(v))\), \(W_v=w(N_X(v))/x\), \(L=\mathbb E_\nu W\), \(\mu=j/y^2\), \(r=2\mu\), \(B=T/y^2\), \(s=(\mu-B)/q\) y \(\sigma=s-r\).

Por BCL 1.2(a), \(i\le I=2/47\). Para racionales, el blow-up por clases independientes preserva el mínimo normalizado: cada clase se coloca íntegra en algún lado sin aumentar el coste, por afinidad con las demás clases fijas. Se multiplica el orden hasta cumplir la hipótesis de BCL. Para capacidades reales se aproxima por racionales y se usa la continuidad del mínimo de una familia finita de costes de corte. La cota \(P_0\) entra como hipótesis. La completación ponderada L04 aporta \(\alpha<919/2500\) bajo \(\beta\ge T\), pues \(\psi(919/2500)=152779/6250000<T_*<T\). Ambos umbrales exceden \(3/128\) y se aplican las mismas guardas de completación. La minimalidad punto a punto da \(y d_v\le x W_v\) y la independencia de la vecindad completa da \(d_v\le d_{\max}:=(919/2500)/(2y)\). La mitad proporcional sobre \(Y\) y la completación de \(X\) tras borrar las aristas internas de \(X\) dan

\[
4Ty^2\le j\le j_{\max}:=I+xk/2-T .
\]

La transferencia es la de B05 y la fórmula para la segunda cota es la de B07. En ambas pruebas regionales se sustituye el umbral en todas las fórmulas y recintos. [Transferencia y completación](../b05/audit.md) · [Guardas B07](../b07/strategy_strategist.md)

## Piso de \(j\) y techo de precio

Sea \(e_v=\int_{N_Y(v)}d\,d\nu\). M1 da \(e_v\le sd_v\) si \(d_v\ge q\) y \(e_v\le\mu-4T(1-d_v)^2\) si \(d_v\le q\). Como \(\mathbb E e_v=\mathbb E d_v^2\) y \(\mathbb E d_v=r\), el término \(e_v-d_v^2+(r+\eta)(d_v-r)\) tiene media cero. Suponga \(\sigma<0\), de modo que \(\mu<T/(xy)\le(64/15)T\). El máximo de la parábola que acota el término en grado bajo es, con \(b=4T\),

\[
Q_\eta(\mu)=\mu-b+\frac{(2b+2\mu+\eta)^2}{4(1+b)}-2\mu(2\mu+\eta).
\]

Para \(\eta=1/100\) se verifica \(Q_\eta(u)<0\) y \(Q_\eta'(u)>0\) en \(u=(64/15)T\). Como la derivada decrece, el techo es negativo en toda la rama baja. Para grado alto el techo es \(r\sigma+(\sigma+\eta)^2/4\), creciente cuando \(\sigma\ge-r\), pues \(s\ge0\) y \(r\ge8T\). Con \(\varepsilon=13/100000\), la desigualdad \((\eta-\varepsilon)^2/4<8T\varepsilon\) excluye \(\sigma\le-\varepsilon\), pues volvería negativa toda la media. Así

\[
j\ge j_*=(Ty-\varepsilon y^2k)/x,\qquad \sigma\le \frac{x}{y^2k}(j-j_*) .
\]

En un recinto con extremo izquierdo \(a\), si el mismo control de grado bajo vale con \(\eta=0\) y \(u=T/[a(1-a)]\), el techo de grado alto es negativo para todo \(-r\le\sigma<0\). Se puede usar \(\varepsilon=0\) allí. Esta comprobación es puntual en el extremo racional del recinto. [Momento puro B05](../b05/strategy.md)

Escriba \(n=\mathbb E(q-d)_+\) y \(V=\mathbb E(d-r)^2\). M1 en forma integrada y Cauchy dan respectivamente

\[
V\le r\sigma+(s-8Tp)n-4T\mathbb E(q-d)_+^2,\qquad V\ge4(r-q)n+4n^2.
\]

Como \(\mathbb E(q-d)_+^2\ge n^2\), se sigue \(g(n):=(4+4T)n^2+Dn\le r\sigma\) para cualquier \(D\le4(r-q)-(s-8Tp)_+\). El consumidor calcula \(D\) uniforme en cada recinto usando \(r\ge2j_*/y^2\) y \(s\le(j_{\max}-T)/(yk)\). Para un \(n_0\ge0\) con \(g(n_0)\ge0\) y \(a_0=g'(n_0)>0\), la tangente de la cuadrática implica

\[
n\le n_0+\frac{r_+ (x/(y^2k))_+}{a_0}(j-j_*),
\]

donde los dos techos constan en el recinto y \(r_+\) se calcula con \(j_{\max}\). En efecto, \(g(n_0)+a_0(n-n_0)\le r\sigma\le r_+(x/(y^2k))_+(j-j_*)\) porque \(j-j_*\ge0\), incluso para \(\sigma<0\). El cálculo permite \(D\) de cualquier signo.

Para \(b\) del soporte de \(\pi\), sea \(S_b=N_Y(b)\) y \(J_b=E_\nu(Y\setminus S_b)\). B07 obtiene \(\bar J=\mathbb E_\pi J_b=\mu-\mathbb E_\nu[dW]\) y M3 da

\[
\bar J\le\mu-rt/h+(C/h)_+n,\qquad
t=\frac{T-i+j}{yk},\quad C=\frac{(P-i+j-T)/y^2-t}{p}.
\]

La compra de M3 llena una vecindad independiente o una fracción uniforme de ella, completando la cuota \(q\) cuando haga falta. El coste se evalúa con \(X\) lleno y los mismos \(i,j,P\). En \(C\), la derivada respecto a \(i\) es \((1/(yk)-1/y^2)/p>0\), y respecto a \(j\) es su opuesta. Así \((C/h)_+\le C_0\) al fijar fuera del recinto un techo de esa cantidad con \(P=P_0\), \(i=I\), \(j=j_*\). Independientemente, \(\mu-rt/h\le J_x(j)=\frac{j}{y^2}[1-2(T-I+j)/(xk)]\). El cálculo verifica

\[
J_x'(j_*)+C_0\frac{r_+(x/(y^2k))_+}{a_0}<0
\]

uniformemente. La concavidad de \(J_x\) y la tangente de \(g\) dan \(\bar J\le J_x(j_*)+C_0n_0\). Los dos reemplazos por \(I\) mayoran sendos términos de una única desigualdad de precio aplicada al corte original. [Compra e identidades B07](../b07/strategy_strategist.md)

## Presupuesto convexo y conversión física

Para cada \(b\), \(a_b=\nu(Y\setminus S_b)>q\) por \(w(S_b)\le\alpha<1/2\). Sea \(F_b=J_b/a_b\) y \(K=\mathbb E_\pi F_b\). La retirada normalizada de cuota \(q\) proporcional en el complemento de \(S_b\) deja una mitad apoyada en \(Y\). Como las aristas internas de \(S_b\) tienen coste cero, su energía en unidades de \(y^2\) es \(\mu-(q/a_b)(\mu+J_b)+(q/a_b)^2J_b\). La condición \(\beta\ge T\) da \((a_b-q)(s-F_b)\ge B>0\). Por tanto \(0\le K<s\) y, por convexidad,

\[
\bar J\ge H(K),\qquad H(f)=qf+\frac{Bf}{s-f}\quad(0\le f<s).
\]

Sea \(\gamma=\mu-d_{\max}q\). Si \(K<\gamma\), la referencia que minimiza \(F_b\) cumple \(\nu(S_b)\ge q\), pues de otro modo \(F_b\ge J_b\ge\mu-d_{\max}q\). Para esa referencia ambas retiradas de masa \(k\), una en \(S_b\) y otra en su complemento, están dentro de la capacidad. Se elige cada retirada con probabilidad igual a la masa relativa de su bloque y se retira proporcionalmente. La retirada \(g\) tiene media \(qw_Y\) punto a punto y coste interno esperado \(k^2F_b\le k^2K\). La mezcla con pesos \(y,x\) de \(w_Y-g,w_X+g\) tiene energía media \(A+\mathbb E E(g)\), donde \(A=x(i+2kP)/(2y)\). De \(\beta\ge T\) se deduce \(K\ge(T-A)/k^2\). El caso \(K\ge\gamma\) se conserva directamente. Juntos dan

\[
K\ge\max\left(0,\min\left\{\gamma,\frac{T-A}{k^2}\right\}\right),\qquad A\le\frac{x(I+2kP_0)}{2y}.
\]

El consumidor obtiene un piso racional uniforme \(F_0\) del miembro derecho y un techo \(s_+\) de \(s\). Si \(F_0\ge s_+\), contradice \(K<s\). Si \(F_0<s_+\), entonces \(\bar J\ge q_-F_0+B_-F_0/(s_+-F_0)\) por monotonía. El cálculo compara ese piso con el techo de precio de forma estricta en los ocho recintos cerrados que cubren \([3/8,4339/10000]\). Quedan cubiertos todo \(j,L\) del mismo corte y ambos extremos del recinto, suficientes para el antecedente abierto del núcleo. [Retirada convexa B06](../b06/audit.md) · [Conversión B07](../b07/strategy_strategist.md) · [Consumidor exacto](density_tail_consumer.py) · [Recinto a \(T\)](density_cap_151_1000_8_T489_20000.json) · [Recinto a \(T_*\)](density_cap_151_1000_8_T48899_2000000.json)

Los intervalos centrados usan los extremos racionales directos y sus recintos por el teorema del valor medio, con derivadas acotadas en cada intervalo cerrado. Los márgenes calculados son diferencias en unidades de \(\bar J\). Las dos pruebas en \(T\) y \(T_*\) evalúan de nuevo todos los términos. El control a \(P_0=19/125\) deja abiertos cuatro intervalos con la misma partición.

En el inventario B04, tras retirar las exclusiones de la sonda B06 y recortar tanto \(x\) como \(i\) al núcleo vigente, la cola intersecta 56 recintos con volumen positivo. Integramos en \(i,L\) para cada extremo de 16 subdivisiones de \(x\), usando que \(i+x(1-x)L\) crece en \(x\) en el dominio. La fracción geométrica en las coordenadas del inventario queda en \([3347/5000,33501/50000]\). El comparador mide el efecto de la nueva guarda sobre los recintos remanentes. La recepción de los prefijos históricos sigue siendo una obligación separada. [Réplica y comparación](density_tail_certificate.py)
