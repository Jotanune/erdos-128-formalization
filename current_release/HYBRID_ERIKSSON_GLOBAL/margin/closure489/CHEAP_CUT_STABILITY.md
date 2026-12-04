# Un descuento uniforme cuando el corte mínimo cuesta a lo sumo 1/25

Sea G un grafo finito simple sin triángulos con pesos reales no negativos de suma uno. Cada arista cuenta una vez en la energía. Sea i el menor coste interno de un corte. **Si i ≤ 1/25, entonces β < 23999999/1000000000 = 0,023999999.** El descuento 10⁻⁹ es independiente del número de vértices. Este enunciado regional utiliza compras físicas y un segundo corte construido con dos raíces. No presupone las estimaciones publicadas de max-cut. Los pesos nulos se pueden suprimir por restricción y extensión por cero.

## Estabilidad de las dos primeras compras

Fijamos $T=3/125-10^{-9}$, suponemos $\beta\ge T$ y elegimos un corte mínimo $X,Y$ con $x=w(X)\le y=1-x$. Escribimos $k=1/2-x$, $u=E(X)$, $j=E(Y)$, $i=u+j$, $C=E(X,Y)$. La mitad proporcional en $Y$ cuesta $j/(4y^2)$, lo cual descarta $x\le1/3$ por $9i/16<T$. Para $x=1/2$ basta la mejor orilla. Así $1/3<x<1/2$. Escribimos $\pi=w_X/x$, $\nu=w_Y/y$, $p=1/(2y)$, $q=k/y$, $\mu=j/y^2$, $r=2\mu$, $d(v)=\mathbb E_\nu A(v,z)$ y $e(v)=\mathbb E_\nu A(v,z)d(z)$ para $v\in Y$. La compra proporcional y la restauración de las aristas internas de $X$ dan $j\ge4Ty^2$ y $j\le i+\psi(x)-T$. Como $i\le0,04$ y $3/125-T\le0,0001$, se cumplen ambas premisas de \(\texttt{small_cut_density}\) y $\mu\le M=203/2000$. [Cota escalar archivada](../../../arxiv_suite_v2/lean_suite/Main_SmallCutScalar.lean) · [Compra de restauración y cota física original](../../../arxiv_suite_v2/lean_suite/Main_SmallCutPhysical.lean)

Sea $s=(\mu-T/y^2)/q$, $\sigma=s-r$ y $K=4T$. Las compras, íntegramente dentro de $Y$, que conservan parte del complemento de una vecindad independiente o retiran parte de ella, dan $e(v)\le\mu-K(1-d(v))^2$ si $d(v)\le q$ y $e(v)\le s\,d(v)$ si $d(v)>q$. Por intercambio de las sumas $\mathbb E e=\mathbb E d^2$ y $\mathbb E d=r$. La cantidad $Z=e-d^2+rd$ tiene media $r^2$. En la primera rama su máximo cuadrático es $A=\mu-K+(K+\mu)^2/(1+K)$. En la segunda vale $Z\le r^2+d\sigma-(d-r)^2$. El numerador $(1+K)(A-r^2)=N(\mu)$, con $N(v)=-(3+4K)v^2+(1+3K)v-K$, crece en $[0,M]$. Se verifica $g=-N(M)/(1+K)>119/10^6$. Por tanto $\sigma\ge0$, ya que $\sigma<0$ haría estrictas ambas ramas. Además,
\[
g\,\Pr(d\le q)+\mathbb E[{\bf1}_{d>q}(d-r)^2]\le r\sigma.
\]
El último paso usa $d\ge0$. [Compras y orientación de los signos del momento](../../../arxiv_suite_v2/lean_suite/Main_ForestPureMoment.lean)

La identidad $\sigma=(xj-Ty)/(y^2 k)$ implica $j\ge Ty/x$. Así $T\le x(i+\psi(x))$. Para $1/3\le x\le3/8$, la cúbica $x(1/25+\psi(x))$ es convexa y ambos extremos están por debajo de $T$. Para $x\ge3/8$ su déficit respecto de $3/125$ es exactamente $(x-2/5)^2(x/2+3/20)$. Resultan
\[
|x-2/5|\le\sqrt{\frac{10^{-9}}{27/80}},\qquad 0\le \sigma\le\frac{10^{-9}}{y^2 k},\qquad i\ge T/x-\psi(x).
\]
En la última banda $q<r$, de modo que $\epsilon=\mathbb E |d-r|\le r\Pr(d\le q)+\sqrt{r\sigma}$ por Cauchy. Todos los promedios posteriores se toman en este mismo grafo y corte.

## La compra anclada y el coloreo de dos raíces

Para $v,z\in Y$ escribimos $a(v,z)=A(v,z)$. Para $b\in X$ y $z\in Y$ ponemos $K_b(z)=A(b,z)$, $F_b(z)=2K_b(z)-1$, $W(z)=\mathbb E_\pi K_b(z)$ y $L=\mathbb E_\nu W=C/(xy)$. Si $d(v)>q$, la vecindad $N_Y(v)$ permite comprar $k$ proporcionalmente y sin energía interna. Completar todo $X$ con esa compra exige
\[
(T-u)d(v)\le xk\,\mathbb E_{\nu,z}a(v,z)W(z).
\]
Al promediar, la parte omitida de $\mathbb Ed$ es a lo sumo $q\Pr(d\le q)$. Se tiene $T-u\ge T/x-1/25>0$. Como $W\in[0,1]$,
\[
L\ge\frac{T/x-1/25}{xk}\left(1-\frac{q\Pr(d\le q)}r\right)-\epsilon/r.
\]

Sea $D=\mathbb E_{b,v,z}a(v,z)(1-K_b(v)-K_b(z))$. En una arista de $Y$ las dos vecindades en $X$ son disjuntas, por lo que $D\ge0$. La identidad $D=r-2\mathbb E d\,W$ da $D\le r(1-2L)+2\epsilon$ cuando se sustituye $L$ por el piso obtenido. Escribamos $m_b=\mathbb E_\nu F_b(v)$, $H=\mathbb E_\pi |m_b|$. Para cada $b$, si $D_b$ es el coste de cobertura anterior con $b$ fijo, vale $|m_b|\le (D_b+2\epsilon)/r$. En particular $H\le(D+2\epsilon)/r$.

Elegimos independiente y proporcionalmente $b_0\in X$ y $v_0\in Y$. Asignamos al sitio $z\in Y$ el signo $F_{b_0}(z)$ y al sitio $b\in X$ el signo $-F_b(v_0)F_{b_0}(v_0)$. El coste esperado de aristas internas de $Y$ es $y^2D/2$, ya que en una arista no pueden ser dos signos positivos. En una arista $bc$ de $X$, tener ambos extremos del mismo signo equivale a que ninguno vea a $v_0$. Tiene probabilidad $-(m_b+m_c)/2\le(|m_b|+|m_c|)/2$. El coste esperado de los internos de $X$ es así a lo sumo $x^2H/2$.

Para $v,z\in Y$ escribimos $J(v,z)=\mathbb E_\pi F_b(v)F_b(z)$ y $S=\mathbb E_{\nu,\nu}J(v,z)^2$. Al multiplicar el indicador de arista $K_b(z)=(1+F_b(z))/2$ por el indicador de igualdad de los signos del nuevo corte, el coste cruzado esperado queda
\[
\frac{xy}4(1+\mathbb E F-B-S),\qquad
B=\mathbb E_{b_0,v_0}\!\left[m_{b_0} F_{b_0}(v_0)\,\mathbb E_\pi F_b(v_0)\right].
\]
El cuadrado $S$ procede de las dos muestras independientes de $X$ tras fijar los dos sitios de $Y$. Tanto $|\mathbb E F|$ como $|B|$ son a lo sumo $H$. Se obtiene un corte físico con coste a lo sumo $(x^2 H+y^2D)/2+xy(1+2H-S)/4$.

## Uso simultáneo de las aristas y los recorridos de longitud dos

Sea $A_2(v,z)=\mathbb E_t a(v,t)a(t,z)$. La ausencia de triángulos da $a(v,z)A_2(v,z)=0$ incluso si se muestrea con reposición. Además $A_2(v,z)\le d(v)$. Por tanto $a+A_2/r\le1+(d(v)-r)_+/r$. La media $\mathbb E a(1+J)=2D$ y $J^2\ge1-2(1+J)$ dan $\mathbb E a J^2\ge r-4D$. Para tres signos,
\[
1-F_b(v)F_b(z)\le(1+F_b(v)F_b(t))+(1+F_b(t)F_b(z)).
\]
Multiplicando por $a(v,t)a(t,z)$ y promediando se obtiene $\mathbb E A_2(1-J)\le4D$, pues cada grado es a lo sumo uno. Como $\mathbb E A_2=\mathbb E d^2\ge r^2$ y $J^2\ge1-2(1-J)$, se sigue $\mathbb E A_2 J^2\ge r^2-8D$. Sumados los dos pisos, y usando $0\le J^2\le1$, queda
\[
S\ge 2r-4D-\frac{8D+\epsilon}{r}.
\]

## Contradicción numérica exacta

El evaluador racional da $\epsilon<0,000084$, $D<0,000515$, $H<0,003552$ y $S>0,36008$. Conservando los extremos racionales sin redondear, el coste esperado del segundo corte es menor que $0,039207$. Sin embargo el primer corte era mínimo y su coste supera $0,039983$. Esto excluye el supuesto $\beta\ge T$. Los extremos presentados son redondeos hacia fuera. El archivo JSON conserva los racionales y la procedencia de cada estimación. [Evaluador](cheap_stability.py) · [Resultados exactos](cheap_stability.json) · [Pruebas físicas de 65 cortes ponderados en seis grafos](two_root_witnesses.json)

A precio exacto $3/125$, las igualdades anteriores fuerzan $x=2/5$, $j=9/250$, $u=1/250$, $d=1/5$ en todos los sitios positivos de $Y$, $L=1/2$ y $D=0$. En cada componente de $Y$ la traza de todo sitio positivo de $X$ forma exactamente una de las dos orillas de una bipartición. El grado físico en $Y$ es $3/25$, por lo que cada componente tiene masa al menos $6/25$ y hay a lo sumo dos. Al orientar $X$ por la componente mayor y elegir en las demás una de las dos orientaciones al azar, el coste interno esperado es a lo sumo $xy/8=3/100<1/25$. Esta explicación de la igualdad utiliza la misma disjunción de vecindades que el argumento cuantitativo.

Los módulos Lean adjuntos formalizan piezas concretas de la nueva prueba. La demostración escrita contiene la conexión física completa; la correspondencia formal entre la compra anclada, la ley de los dos sitios y el coste del nuevo corte es una obligación separada. El resultado previo más cercano es el Teorema 69.1, cuyo extremo de igualdad se analiza arriba. El nuevo descuento regional por sí solo no controla los grafos con corte mínimo superior a $1/25$.
