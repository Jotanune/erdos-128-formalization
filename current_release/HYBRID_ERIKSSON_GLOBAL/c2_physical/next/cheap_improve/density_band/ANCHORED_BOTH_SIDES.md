# Aprovechar ambas orillas del intervalo de \(W\)

En las hipótesis del [techo puntual anclado](ANCHORED_SITE.md), el corte de coste mínimo implica además \(W(v)\ge\alpha d(v)\), con \(\alpha=y/x\), para los sitios de peso positivo. Sea \(h\ge q\), \(c\le1\) y \(s_h=\mathbb E(h-d)_+\). Si \(d\ge h\), usamos \((d-h)W\le(1-c)(d-h)\). Si \(d<h\), usamos \((d-h)W\le\alpha d(d-h)\). Al promediar en la misma ley de sitios se obtiene
\[
  \mathbb E(dW)\le hL +(1-c)(r-h)+(1-c-\alpha h)s_h
                   +\alpha\,\mathbb E(h-d)_+^2 .
\]
Aquí \(s_h\le(\sqrt{(r-h)^2+V}-(r-h))/2\) por Cauchy. Para \(h\le r\), \((h-d)_+^2\le(r-d)^2\) punto a punto; para \(h>r\) se cumple \(\mathbb E(h-d)_+^2\le\mathbb E(h-d)^2=V+(h-r)^2\). Por consiguiente podemos reemplazar el coeficiente de \(s_h\) por su parte positiva y el último momento por \(V+(h-r)_+^2\). La prueba vale asimismo con cualquier \(0\le\alpha_0\le y/x\), que es lo que utilizan las cajas racionales. En particular, si \(r\ge q\),
\[
 D \ge r(1-2L) - (1-c-\alpha r)_+\sqrt V -2\alpha V .
\]
En los intervalos se usan además precios \(h\) vecinos de \(r\). [Primer cálculo](gate_v14.py) · [Segundo cálculo](check_v14.py).

