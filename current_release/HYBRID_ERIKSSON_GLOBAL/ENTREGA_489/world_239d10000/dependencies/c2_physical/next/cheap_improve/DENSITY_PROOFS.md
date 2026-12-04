# Cota del corte barato con techo certificado de densidad

Sea un grafo finito simple libre de triángulos con pesos en el símplex. La densidad dirigida es \(\rho=2(i+xyL)\), donde \(i\) es el coste interno de un corte mínimo y \(L=\mathbb E_\nu W\) su cobertura desde \(X\). La prueba de partida y las construcciones sobre dos raíces usan las convenciones de [CHEAP_IMPROVED.md](CHEAP_IMPROVED.md).

## Resultados

* Si \(\beta\ge239/10000\) y \(\rho\le3/10\), entonces \(i>1/25\). Dos evaluaciones exactas, diferentes tanto en intervalos como en las decisiones de subdivisión, cubren todo el dominio. [Recibo](paired_239d10000_1d25_3d10_0.json).
* Si \(\beta\ge239/10000\) y \(\rho\le3197/10000\), entonces \(i>997/25000=0,03988\). Primero se descarta \(i\le319/8000\); el segundo par de verificadores descarta \(319/8000\le i\le997/25000\). [Primer recuento](density_239d10000_319d8000_3197d10000.json) · [Segundo recuento](recheck_239d10000_319d8000_3197d10000.json) · [Franja restante](paired_239d10000_997d25000_3197d10000_319d8000.json).

* El cierre completo del corte barato a 239/10000 se extiende hasta ρ≤151/500=0,302. El último par de replays descarta 997/25000≤i≤1/25 y utiliza el piso 997/25000 demostrado arriba. [Recibo](paired_239d10000_1d25_151d500_997d25000.json).
* Si β≥19/800 y ρ≤3197/10000, se verifica i>3947/100000. [Recibo](paired_19d800_3947d100000_3197d10000_0.json).

## Nuevas desigualdades físicas

Para un vértice de \(Y\) con peso positivo, la minimalidad del corte bajo un cambio de orilla da \(xW(v)\ge y d(v)\). En sitios de peso nulo el promedio no recibe contribución. Denótese \(\alpha=y/x\). Integrando \((W-\alpha d)(1-W)\ge0\), usando \(D=r-2\mathbb E_\nu dW\), se obtiene
\[
 \operatorname{Var}_\nu W\le L(1-L)-\alpha(r+D)/2,\qquad
 \mathbb E_\nu M^2\le 1-2\alpha(r+D)
\]
para \(M=2W-1\). Cauchy da
\[
 [r(1-2L)-D]^2\le4V \operatorname{Var}_\nu W,\qquad
 h:=\mathbb E_\tau M^2\le1-2\alpha(r+D)+\sqrt V/(2r).
\]
La última cota usa \(\operatorname{Var}_\nu(M^2)\le1/4\) por \(0\le M^2\le1\) y \(d\tau=d\,d\nu/r\). [Fuente Lean](CutCoverageVariance.lean).

Para todo \(b\in X\), sean \(m_b=\mathbb E_\nu F_b\) y \(\theta_b=\mathbb E_\tau F_bM\). Tenemos \(|\theta_b|\le\sqrt h\), \(\mathbb E_\pi\theta_b=h\), \(\mathbb E_\pi m_b=2L-1=:a\). Para cualquier techo \(m\ge\sup_b m_b\), \(m\ge0\), se sigue que
\[
 B=a-mh+\mathbb E_\pi[(m-m_b)\theta_b]\le a+(m-a)\sqrt h-mh.
\]
El evaluador maximiza la parábola \(a+(m-a)v-mv^2\) en \(0\le v\le\min(1,\sqrt{\bar h})\), utilizando la cota superior anterior de \(h\). Cuando sólo se conoce \(a\le a_+\), se sustituye \(a_+\) porque \(1-v\ge0\). Por la identidad de densidad, para techo \(h_\rho\) y piso \(i_0\) se cumple \(L\le(h_\rho/2-i_0)/(xy)\).

## Cómo se obtiene la parametrización cuando el discriminante anterior falla

Se fija \(I\) como techo de \(i\). Se descarta \(x\le1/3\) por la compra proporcional en \(Y\) y \(x=1/2\) tomando la mejor orilla. De \(X+qY\) se deduce
\[
 j\le \frac{I+(h_\rho/2-I)q-T}{1-q^2}.
\]
En efecto, \(T\le i-j+q(h_\rho/2-i)+q^2j\) y \(1-q>0\). Se usa también \(j\le I\), \(j\le I+\psi(x)-T\), \(j\ge4Ty^2\). Bajo \(\sigma<0\) se tendría \(j<Ty/x\).

Por ausencia de triángulos y las dos compras físicas, \(e\le\mu-K(1-d)^2\) en \(d\le q\), \(e\le(r+\sigma)d\) en \(d>q\), donde \(K=4T\). La función
\[
 H=e-d^2+(r+u)(d-r)
\]
tiene media exactamente cero para cualquier \(u\). En \(d\le q\), completando cuadrados sobre la recta real se obtiene un techo
\[
 N(\mu)/(1+K) + u\{K-(1+2K)\mu\}/(1+K)+u^2/(4(1+K)),
 \quad N(\mu)=-(3+4K)\mu^2+(1+3K)\mu-K.
\]
En \(d>q\) tenemos \(H\le \sigma d-(d-r)^2+u(d-r)\). Para \(u=0\) es negativo cuando \(\sigma<0\), porque \(d>q>0\). Si en una celda se obtiene un techo uniforme \(\bar\sigma<0\), entonces \(H\le\bar\sigma q_{\min}+u^2/4\). La prueba por intervalos empieza en \(1/3\le x<1/2\), verifica la monotonía de \(N\) sobre todos los \(\mu\) permitidos en cada celda y ensaya un \(u\) racional si hace falta. Para los casos promovidos las dos ramas tienen techo estricto negativo, lo que contradice \(\mathbb E H=0\). Por tanto \(\sigma\ge0\).

Se conserva \(T\le x(I+\psi(x))\); en \(1/3\le x\le3/8\), la cúbica es convexa y el precio supera ambos valores extremos en cada ejecución certificada. Para \(x>3/8\), sean
\[
 \Phi=3/125-T+(I-1/25)x-(x-2/5)^2(x/2+3/20),\qquad \lambda=I+x(1/2-x)/2-T-j.
\]
Valen \(\Phi\ge0,\ 0\le\lambda\le\Phi/x\), y \(i\ge I-\lambda\). Así \(\lambda=f\Phi/x,\ 0\le f\le1\). Se descarta \(x\ge49/100\) por \(\Phi<0\) en esa zona. En \(3/8\le x\le49/100\) y \(0\le f\le1\), el verificador reproduce los presupuestos físicos congelados y las nuevas desigualdades de esta nota con raíces cuadradas racionales redondeadas hacia fuera. Los únicos descartes son contradicciones estrictas o subdominios físicamente vacíos.

El archivo [central_obstructions.json](central_obstructions.json) reúne puntos racionales del modelo escalar con techo en \(\rho\) e identidad de covarianza. El modelo reforzado con CUT-ALL conserva los testigos de ρ=0,315 y 0,3197 a 239/10000. [Testigos CUT-ALL](central_obstructions_cutall.json). Adicionalmente se verificaron las desigualdades en 30 cortes mínimos de seis grafos ponderados, incluyendo pesos nulos. [Control físico](density_controls.json). En estas tablas, los datos describen factibilidad de las desigualdades proyectadas. La existencia de un grafo con esas coordenadas sigue abierta.


