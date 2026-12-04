# Varianza del grado con parámetro de traslación

Sea \(d(v)\) el grado normalizado en la orilla \(Y\), \(e(v)=\mathbb E_z A(v,z)d(z)\), \(r=\mathbb E d=2\mu\), \(V=\mathbb E(d-r)^2\) y \(s=r+\sigma\). La simetría da \(\mathbb E e=\mathbb E d^2\). Las compras físicas implican \(e\le\mu-K(1-d)^2\) para \(d\le q\), y \(e\le sd\) para \(d>q\).

Para cualquier \(0<\gamma<1\) y cualquier \(h\) real, si en todo \(t\in[0,q]\) se verifica
\[
 K(1-t)^2-\mu+s t+(1-\gamma)(t-r-h)^2\ge0,
\]
entonces \(\gamma V\le r\sigma+(1-\gamma)h^2\).

En ambas ramas se cumple \(e\le sd+(1-\gamma)(d-r-h)^2\). Se promedia: el lado izquierdo es \(V+r^2\), el derecho \(sr+(1-\gamma)(V+h^2)\). Reordenar da la cota. Cada implementación escoge \(h,\gamma\) racionales, verifica el mínimo de un polinomio cuadrático en un intervalo continuo y conserva únicamente presupuestos con coeficientes certificados. Cero siempre es uno de los valores ensayados para \(h\).
