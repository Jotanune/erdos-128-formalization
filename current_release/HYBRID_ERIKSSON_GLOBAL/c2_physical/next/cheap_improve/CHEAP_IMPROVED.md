# Un corte mínimo de coste a lo sumo \(1/25\) implica \(\beta<0,02397\)

**Teorema.** En todo grafo simple finito libre de triángulos con pesos reales no negativos de suma uno, si el mínimo coste interno de un corte es \(i\le1/25\), entonces \(\beta<2397/100000\). El descuento respecto de \(3/125\) es \(3/100000\). La prueba usa la rama inicial de CHEAP_CUT_STABILITY.md y la compra de restauración de la suite. Los nuevos ingredientes son una compra anclada completada en ambos regímenes, un segundo corte cuya raíz en \(Y\) se escoge según el grado y una contracción de norma al cuadrado \(4/27\) que controla su coste cruzado. Las partes nuevas cuentan con prueba escrita y dos verificadores racionales. La formalización Lean del argumento anterior de \(10^{-9}\) corresponde a otro frente.

## Hipótesis y región de dos variables

Suponemos \(\beta\ge T=2397/100000\). Fijamos un corte de coste mínimo \(i\), con orillas de masas \(x\le y=1-x\); \(u,j\) son sus energías internas y \(C\) el cruce, todo sin ordenar. Ponemos \(I=1/25,\ k=1/2-x,\ q=k/y,\ p=1-q\). Si \(x\le1/3\), la compra proporcional en \(Y\) cuesta a lo sumo \(9I/16<T\). Si \(x=1/2\), la mejor de las dos orillas cuesta a lo sumo \(I/2<T\). En adelante \(1/3<x<1/2\). Denotamos por \(\pi,\nu\) las leyes normalizadas sobre \(X,Y\). Para \(v,z\in Y\), \(a(v,z)\) indica la arista, \(d(v)=\mathbb E_z a(v,z)\), \(e(v)=\mathbb E_z a(v,z)d(z)\), \(\mu=j/y^2,\ r=2\mu=\mathbb E d\), \(V=\operatorname{Var}_\nu d\).

De la compra proporcional y la restauración de la suite recibimos \(j\ge4Ty^2,\ j\le i+\psi(x)-T\). La guarda escalar congelada da \(\mu\le M=203/2000\) porque \(3/125-T\le1/10000\). Escribimos \(K=4T,\ s=(\mu-T/y^2)/q,\ \sigma=s-r\). Las dos compras internas en \(Y\) implican \(e(v)\le\mu-K(1-d(v))^2\) si \(d(v)\le q\), y \(e(v)\le s\,d(v)\) si \(d(v)>q\). Además \(\mathbb E e=\mathbb E d^2\). Para recordar por qué \(\sigma\ge0\), \(Z=e-d^2+rd\) tiene media \(r^2\), mientras la primera rama tiene \(\sup Z<r^2\) pues \(N(m)=-(3+4K)m^2+(1+3K)m-K\) es creciente en \([0,M]\) y \(N(M)<0\). En la segunda, \(Z\le r^2+d\sigma-(d-r)^2\); \(\sigma<0\) sería contradictorio también si una de las ramas tiene masa cero. Estas comprobaciones son específicas de \(T\). [Prueba de partida](../../../margin/closure489/CHEAP_CUT_STABILITY.md).

La identidad \(\sigma=(xj-Ty)/(y^2 k)\) da \(T\le x(I+\psi(x))\). La cúbica de la rama \(x\le3/8\) es convexa y sus extremos quedan por debajo de \(T\). En \(x>3/8\), \(\psi=xk/2\) y
\[
  \Phi=(3/125-T)-(x-2/5)^2(x/2+3/20)\ge0 .
\]
Tomamos \(\lambda=I+\psi-T-j\). Entonces \(0\le\lambda\le\Phi/x\), \(i\ge I-\lambda\), y
\[
  \sigma=(\Phi-x\lambda)/(y^2 k),\qquad
  c=(T-I+j)/(xk)=1/2-\lambda/(xk)\le (T-u)/(xk).
\]
Basta recorrer \(x\) en la banda anterior y \(\lambda=f\Phi/x,\ 0\le f\le1\); si \(\Phi=0\), cualquier \(f\) da la misma caja física.

## Una varianza y una compra para la rama baja

Elija \(0<\gamma\le1\) tal que para todo \(0\le t\le q\),
\[
 K(1-t)^2-\mu+s t+(1-\gamma)(t-r)^2\ge0.
\]
En la rama baja esto da \(e-d^2-(s-2r)(d-r)\le r\sigma-\gamma(d-r)^2\). En la alta, \(e\le sd\) da la misma cota con \(\gamma=1\). Promediando, \(V\le r\sigma/\gamma\). El evaluador elige un \(\gamma\) racional para cada rectángulo y certifica un polinomio cuadrático en todo el intervalo continuo. Sea \(\eta=\mathbb E(q-d)_+\). Por Cauchy,
\[
 \eta\le \frac{\sqrt{(r-q)^2+V}-(r-q)}{2}.
\]

Para \(b\in X,\ z\in Y\), sean \(K_b(z)=A(b,z)\), \(W(z)=\mathbb E_\pi K_b(z)\), \(L=\mathbb E_\nu W\), \(D=r-2\mathbb E_\nu dW\). Al no haber triángulos, sobre una arista \(vz\), \(K_b(v)+K_b(z)\le1\), luego \(D\ge0\). Escribimos \(A_W(v)=\mathbb E_z a(v,z)W(z)\). Para \(d\ge q\), llenar todo \(X\) y comprar \(q/d\) de la vecindad independiente de \(v\) en \(Y\) da \(A_W(v)\ge cd\). Para \(d<q\), llenamos toda la vecindad y la fracción \(t=(q-d)/(1-d)\) del resto de \(Y\), además de \(X\). El coste de esta mitad es
\[
 u+xy[tL+(1-t)A_W(v)]+y^2[t^2\mu+t(1-t)e(v)] .
\]
Usando \(T\) como piso y \(e(v)\le\mu-K(1-d)^2\), obtenemos en ambas ramas
\[
 A_W(v)\ge cd+\frac{(q-d)_+}{p}\left[c-L-\frac yx\{\mu-pK(1-d)\}\right].
\]
En particular, con cualquier piso \(c\) y techo de \(L\) de las formas anteriores,
\[
 D\le r(1-2c)+\frac{2\eta}{p}\max\!\left(0,L-c+\frac yx\{\mu-pK(1-q)\}\right).
\]
Aquí se ha promediado directamente \(A_W\); no hay sustitución de \(\mathbb E dW\) por un producto de medias.

## El corte de dos raíces con la ley de grado

Elegimos \(b_0\sim\pi\) y, de manera independiente, \(v_0\sim\tau\), donde \(\tau(v)=d(v)\nu(v)/r\). Escribimos \(F_b(z)=2K_b(z)-1\), \(m_b=\mathbb E_\nu F_b\) y \(M(z)=\mathbb E_\pi F_b(z)=2W(z)-1\). Los signos de \(Y\) son \(F_{b_0}(z)\), y los de \(X\) son \(-F_b(v_0)F_{b_0}(v_0)\). Definamos
\[
 g(v)=\mathbb E_{z,b}a(v,z)(1-K_b(v)-K_b(z)),\qquad D_1=\mathbb E d(v)g(v).
\]
Tenemos \(0\le g\le d,\ \mathbb E g=D\). Por Cauchy, \(D_1-rD\le\sqrt{V D_1}\) pues \(g^2\le dg\). Así
\[
 D_1\le\min\left(D,\left[\frac{\sqrt V+\sqrt{V+4rD}}2\right]^2\right).
\]
Para cada \(b\), sea \(D_b=\mathbb E_{v,z}a(v,z)(1-K_b(v)-K_b(z))\); \(\mathbb E_\pi D_b=D\) y \(\mathbb E_\tau F_b=-D_b/r\le0\). Si \(m_b>0\), entonces \(r m_b\le\sqrt{V(1-m_b^2)}\) por Cauchy aplicada a \(d-r\) y \(F_b-m_b\). Por tanto
\[
 m_b\le m_*=\sqrt{V/(r^2+V)},\qquad L\le(1+m_*)/2 .
\]
La contribución interna esperada de \(Y\) es \(y^2D/2\). En una arista \(bc\) de \(X\), la probabilidad de igualdad de signos es \((D_b+D_c)/(2r)\), puesto que las vecindades son disjuntas. Al promediar y acotar cada grado normalizado en \(X\) por uno, el coste interno de \(X\) es a lo sumo \(x^2D/(2r)\).

Sea \(J(v,z)=\mathbb E_\pi F_b(v)F_b(z)\), \(S=\mathbb E_{\tau,\nu}J(v,z)^2\). La expansión directa de los indicadores en la arista de cruce da \(xy(1+B-S)/4\), donde
\[
 B=\mathbb E_\pi m_b[1-\mathbb E_\tau F_b M].
\]
Cada corchete es no negativo y su media es \(1-\mathbb E_\tau M^2\le1\), lo que ya da \(B\le m_*\).

Para el refuerzo cuantitativo, sea \(U:L^2(\pi)\to L^2(\tau)\), \((Uh)(v)=\mathbb E_b F_b(v)h(b)\). Tiene norma de Hilbert–Schmidt uno y por tanto es una contracción. Escribamos \(N=\mathbb E_b F_b[1-\mathbb E_\tau F_b M]\), que está definido incluso en los sitios de grado cero, y cumple \(|N|\le1\). En \(L^2(\tau)\) tenemos \(M=U1\) y \(N=U(I-U^*U)1\). Para todo \(0\le t\le1\), \(4/27-t(1-t)^2=(4/3-t)(t-1/3)^2\ge0\). El teorema espectral en dimensión finita aplicado a \(U^*U\) da \(\mathbb E_\tau N^2\le4/27\). Como \(\mathbb E_\tau F_b\le0\), resulta \(B\le\mathbb E_\nu[(1-d/r)N]\). Con \(z=\sqrt V/r,\ n=\mathbb E_\nu N^2\),
\[
 B\le z\sqrt n,\qquad n\le4/27+z\sqrt n .
\]
La segunda desigualdad usa \(\mathbb E_\nu N^4\le n\). Así
\[
 B\le \min\left(m_*,\,\frac z2(z+\sqrt{z^2+16/27})\right).
\]

Por último, \(A_2(v,z)=\mathbb E_t a(v,t)a(t,z)\) satisface \(d(v)a(v,z)+A_2(v,z)\le d(v)\), por ausencia de triángulos, también con repeticiones. En una arista \(\mathbb E[d(v)a(v,z)(1+J(v,z))]=2D_1\). De \(J^2\ge1-2(1+J)\) se obtiene \(\mathbb E daJ^2\ge\mathbb E d^2-4D_1\). Para signos,
\[
  1-F_b(v)F_b(z)\le (1+F_b(v)F_b(t))+(1+F_b(t)F_b(z)).
\]
Multiplicando por \(a(v,t)a(t,z)\) y promediando se obtiene \(\mathbb E A_2(1-J)\le4D_1\). Como \(\mathbb E A_2=\mathbb E d^2\), resulta \(\mathbb E A_2J^2\ge\mathbb E d^2-8D_1\). Por tanto
\[
 S\ge 2r+(2V-12D_1)/r\ge2r-12D_1/r.
\]

## Contradicción racional y alcance

En cada celda del dominio se acotó por arriba
\[
 \frac{x^2D}{2r}+\frac{y^2D}{2}+\frac{xy}4(1+B-S)
\]
y por abajo \(i\ge I-\lambda\). El corte original es mínimo. Una cota superior estrictamente inferior a \(I-\lambda\) para el coste esperado del segundo corte da la contradicción. El primer evaluador recorrió 8.892 rectángulos con margen mínimo superior a \(0,00037431\). La implementación independiente recorrió 19.440 rectángulos con malla diádica, reglas generales de intervalos y una selección distinta del coeficiente de varianza; su margen mínimo supera \(0,00025287\). Los controles físicos exactos enumeraron 1.126 asignaciones de raíces sobre 59 cortes en C5, C7, Petersen, Clebsch, Wagner y Grötzsch. La compra anclada se verificó en 192 sitios bajos y 191 altos. [Recibo primario](bound_2397d100000.json) · [Segundo recibo](independent_2397d100000.json) · [Controles físicos](physical_controls.json).

### Descartar la cola inferior de densidad a umbrales aún más bajos

Para \(T>9I/16\) y \(T>I/2\) se conserva \(1/2<y<2/3\). La compra \(X+qY\) y la compra proporcional en \(Y\) implican \(j\ge4Ty^2\), \(T\le i-(1-q^2)j+qC\), de donde
\[
 P=i+C\ge I+\frac{y(4Ty-I)}{y-1/2}\ge\frac{32T}{3}-3I.
\]
Tras multiplicar la segunda desigualdad por \(y-1/2>0\), la diferencia es \(4T(y-2/3)(y-(2-3I/(4T)))\ge0\). En particular, a \(T=239/10000\) resulta \(\rho\ge506/1875\), y a \(T=19/800\) resulta \(\rho\ge4/15\). El frente barato no necesita una demostración adicional para \(\rho<1243/5000\) en ninguno de estos dos objetivos.

### Primer obstáculo para \(0,0239\) y \(0,02375\)

El sistema escalar proyectado de varianza, déficit, correlación y precio admite valores racionales explícitos en \(x=2/5,\ i=1/25,\ j=i+xk/2-T\). El archivo adjunto verifica los dos sistemas exactamente. Incluso el presupuesto \(V\le r\sigma\), correspondiente al mejor \(\gamma=1\), es compatible con los valores. Sus techos de coste son mayores que \(i\). Ambos perfiles tienen \(\rho=43/125=0,344\). Se trata de un obstáculo para la cadena de cotas escalares del informe. La realización de esos momentos por un grafo físico no se presupone. La información adicional sobre la estructura común de las trazas y sobre las colas de densidad alta permanece disponible. [Perfiles y comprobaciones](projected_obstructions.json).

### Reproducción

    python -B certify.py 2397/100000 40000 12
    python -B independent.py 2397/100000 65536 16
    python -B physical_controls.py
    python -B frontier.py


