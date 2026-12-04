# El tope de grado total en el corte sesgado

Fijados \(T\ge19/800\) y un grafo admisible con \(\beta\ge T\), la monografía formalizada demuestra que cada vértice tiene grado ponderado menor que \(\delta=373/1000\). En efecto, \(\delta\ge1/3\), \(T>0\) y la envolvente de completación en esta masa es \(3\delta^2/2-5\delta/4+9/32=47387/2000000=0,0236935<19/800\). El teorema aplica a cualquier peso con presupuesto unitario. [Lema fuente](../../../../../arxiv_suite_v2/lean_suite/Main_ForestSiteDomain.lean).

Elija un corte de mínimo coste interno. Para \(v\in Y\) de peso positivo, escriba \(W=d_X(v)/x,\ d=d_Y(v)/y,\ \alpha=y/x,\ a=\delta/x\). El cambio de orilla y el grado total dan simultáneamente \(\alpha d\le W\le a-\alpha d\). Multiplicar las dos diferencias no negativas y promediar da
\[
  \operatorname{Var}_\nu W \le aL-L^2-a\alpha r+\alpha^2(r^2+V).
\]
Aquí \(L=\mathbb E_\nu W,\ r=\mathbb E_\nu d,\ V=\operatorname{Var}_\nu d\). Junto con
\[
 (r(1-2L)-D)^2\le4V\operatorname{Var}_\nu W
\]
se obtiene una exclusión particularmente efectiva para el tramo estrecho al este de \(0,302\). Los vértices de peso cero aportan cero a ambas integrales. [Implementación formal](../DensityBandCap.lean).

Además, en cada vértice soportado de \(X\) se cumple \(d_X(b)\le d_Y(b)\), luego \(d_X(b)\le\delta/2\). En una arista \(bc\) de \(X\), la ausencia de triángulos impide dos adyacencias a la raíz \(v\) de \(Y\). Bajo la ley \(\tau=d\nu/r\), el valor medio del signo \(F_b\) es \(-D_b/r\). Así la probabilidad de igualdad de ambos signos en la arista es \((D_b+D_c)/(2r)\). La contribución interior esperada de \(X\) alcanza exactamente
\[
 \frac{x}{2r}\mathbb E_\pi[D_b d_X(b)] \le \frac{x\delta}{4r}D.
\]
El promedio es sobre el mismo grafo y el mismo corte, con \(D=\mathbb E_\pi D_b\). El verificador conserva el mínimo entre este valor y el techo congelado \(x^2D/(2r)\).

## Uso simultáneo de los dos extremos de densidad

Si \(i_{\mathrm{bajo}}\le i\le I\) y \(\rho\in[\rho_-,\rho_+]\), entonces
\[
 \frac{\rho_-/2-I}{xy}\le L\le\frac{\rho_+/2-i_\mathrm{bajo}}{xy}.
\]
En la malla también se aplica \(i\ge I-\lambda\) y \(L\le(1+m_*)/2\). Esto limita la parábola \(aL-L^2\), el cuadrado \((L-1/2)^2\) y el valor absoluto en la identidad de covarianza. El segundo evaluador calcula \(aL-L^2=a^2/4-(L-a/2)^2\) con intervalos generales. El primero maximiza directamente la parábola sobre todo el intervalo de \(L\).

## Casos donde el presupuesto inicial deja abierto el signo de σ

Sobre \(\sigma<0\), se separa la masa \(x\) y la densidad interna normalizada \(\mu\) en rectángulos racionales. Se conserva \(j=\mu y^2\), la compra proporcional, \(\mu\ge4T\) y \(\sigma=(xj-Ty)/(y^2k)<0\). Cuando el discriminante antiguo o su pequeña corrección afín bastan, el promedio de \(e-d^2+(r+u)(d-r)\) tiene un techo estrictamente negativo. En los demás casos se prueba un presupuesto superior \(V\le(r\sigma+(1-\gamma)h^2)/\gamma\) usando el criterio [de la parábola trasladada](TILTED_VARIANCE.md). Un techo negativo ya excluye la celda. Para las demás se encadena con el límite de \(\operatorname{Var}W\), el déficit y la compra anclada del mismo corte. Se vuelve a la parametrización \(x,f\) sólo después de verificar en el intervalo entero que toda alternativa con \(\sigma<0\) es imposible.

