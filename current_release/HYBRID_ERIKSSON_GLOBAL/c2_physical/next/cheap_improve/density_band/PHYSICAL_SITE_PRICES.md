# Precios de sitio y coste del corte de dos raíces

Para un grafo finito simple sin triángulos con pesos positivos en el soporte, fijemos un corte de coste interno mínimo, de masas \(x\le y\), y usemos las leyes normalizadas \(\pi,\nu\) de las dos orillas. Con \(d=d_Y/y,\ W=d_X/x,\ \alpha=y/x,\ a=\delta/x,\ r=\mathbb E_\nu d,\ V=\operatorname{Var}_\nu d,\ L=\mathbb E_\nu W\), las hipótesis \(\beta\ge T\ge19/800\) dan \(\delta=373/1000\), \(\alpha d\le W\le a-\alpha d\) y \(0\le d\le\delta/(2y)\). Las ecuaciones para \(e,q,s,\mu,K\) y la compra anclada se demuestran en [el argumento de base](../CHEAP_IMPROVED.md).

## Precio lineal en la pareja \((d,W)\)

Sea \(U(t)=\mu-K(1-t)^2\) en \(0\le t\le q\), y \(U(t)=st\) en \(t>q\). Para cada \(h\ge0,\ \lambda\ge0,\ b\in\mathbb R\),
\[
 \mathbb E_\nu[dW]\le hL+
 \sup_{0\le t\le\delta/(2y)}
    \{(t-h)W_h(t)+\lambda(U(t)-t^2)-b(t-r)\},
\]
donde \(W_h(t)=\alpha t\) para \(t<h\) y \(W_h(t)=a-\alpha t\) para \(t\ge h\). En efecto, a la esperanza del miembro izquierdo se puede sumar \(\lambda\mathbb E_\nu(e-d^2)-b\mathbb E_\nu(d-r)=0\), se resta \(hL\) y se usan simultáneamente \(e\le U(d)\) y el extremo de \(W\) del signo correcto. El supremo se restringe a cuatro intervalos cuadráticos y se calcula en los extremos y en el vértice si corresponde. Una implementación expande coeficientes. Otra interpola cada parábola en tres puntos y comprueba su signo sin aproximaciones. En \(q\) se pueden admitir ambas cotas en el máximo como relajación cerrada. La prueba vale para ambos signos de \(\sigma=s-r\). [Primer cálculo](joint_rows.py) · [Segundo cálculo](joint_check.py).

## Tres reducciones de coste

Con \(F_b=2A(b,\cdot)-1\), \(M=\mathbb E_\pi F_b=2W-1\), \(\tau=d\nu/r\) y \(h_\tau=\mathbb E_\tau M^2\), el producto del dominio \((W-\alpha d)(a-\alpha d-W)\ge0\) da
\[
 \mathbb E_\nu M^2\le 1+4(a-1)L-4a\alpha r+4\alpha^2(r^2+V).
\]
Cauchy aplicado a \(M^2-1/2\) y \(d-r\), usando \(0\le M^2\le1\), permite elevar este techo en \(\sqrt V/(2r)\) para acotar \(h_\tau\).

Escribamos \(\theta_b=\mathbb E_\tau F_bM\). La prueba del operador en el argumento de base da \(B=\mathbb E_\pi m_b(1-\theta_b)\) y \(N=\mathbb E_\pi F_b(1-\theta_b)\) con \(\mathbb E_\nu[(1-d/r)N]\le z(z+\sqrt{z^2+16/27})/2\), donde \(z=\sqrt V/r\). Además \(\mathbb E_\tau F_b=-D_b/r\) y \(1-\theta_b\ge1-\sqrt{h_\tau}\ge0\). Por consiguiente
\[
 B\le\frac z2(z+\sqrt{z^2+16/27})-\frac{D}{r}(1-\sqrt{h_\tau}).
\]
En la malla se combina el término lineal en \(D\) con las contribuciones de coste interior antes de introducir el techo de \(D\).

Finalmente, \(g(v)=\mathbb E_z A(v,z)(1-W(v)-W(z))\) cumple \(0\le g(v)\le d(v)(1-\alpha d(v))-\alpha e(v)\). Cauchy aplicado al indicador del vecino y \(d(z)-r\) da \(e(v)\ge rd(v)-\sqrt{Vd(v)(1-d(v))}\). Por tanto
\[
  0\le g(v)\le G:=\frac{(1-\alpha r)_+^2}{4\alpha}+\frac{\alpha\sqrt V}{2},\qquad
  D_1=\mathbb E_\nu[dg]\le rD+\sqrt{VGD}.
\]
En la última cota se usó \(\mathbb E g^2\le G\mathbb E g=GD\). El techo \(D_1\le\delta D/(2y)\) sigue disponible. El recibo racional usa el menor de los techos demostrados.

En la rama \(\sigma<0\), el último paso también compara directamente el coste del nuevo corte con \(i\ge\max(i_{\rm bajo},T+j-\psi(x))\). La malla de este paso recorre \((x,\mu)\), por lo que incluye \(\Phi<0\) y los casos fuera de \(0\le f\le1\). La rama \(\sigma\ge0\) se parametriza por \((x,f)\). [Primer verificador](gate_v9.py) · [Segundo verificador](check_v9.py).

