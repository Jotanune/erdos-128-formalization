# Cota puntual para los sitios que pueden llenar la compra anclada

Sea \(G\) un grafo finito simple sin triángulos con pesos unitarios. Fijemos un corte \(X,Y\), de pesos \(0<x\le y=1-x\), con \(x<1/2\). Sean \(k=1/2-x,\ q=k/y>0\), \(d(v)=w(N_Y(v))/y,\ W(v)=w(N_X(v))/x\) para \(v\in Y\), y \(A_W(v)=\mathbb E_{z\sim\nu}A(v,z)W(z)\) para la ley \(\nu=w|_Y/y\). Si \(\beta\ge T\), \(u=E(X)\) y \(c\le(T-u)/(xk)\), entonces
\[
           d(v)\ge q\quad\Longrightarrow\quad W(v)\le1-c .
\]

En efecto, \(N_Y(v)\) es independiente. La mitad física formada por \(X\) y la fracción \(q/d(v)\) de \(N_Y(v)\) cuesta \(u+xyq A_W(v)/d(v)\), luego \(A_W(v)\ge cd(v)\). Sobre toda arista \(vz\), las vecindades de \(v,z\) en \(X\) son disjuntas, de modo que \(W(v)+W(z)\le1\). Esto da \(A_W(v)\le d(v)(1-W(v))\). Se divide por \(d(v)\ge q>0\). La prueba vale para cualquier corte, incluso cuando \(u\ge T\). [Formalización de las dos desigualdades en una ley finita](../AnchoredCoverageCap.lean) · [Prueba de la compra física en el grafo original](../CompletedAnchor.lean).

Para \(h\ge q,\ c\le1,\ r=\mathbb E d,\ V=\operatorname{Var}d,\ L=\mathbb E W\), se deduce
\[
   \mathbb E[dW]\le hL+(1-c)\mathbb E(d-h)_+
       \le hL+\frac{1-c}{2}\bigl(r-h+\sqrt{(r-h)^2+V}\bigr).
\]
La primera desigualdad usa \(W\ge0\) cuando \(d<h\), y el techo puntual cuando \(d>h\). La segunda usa \((d-h)_+=(d-h+|d-h|)/2\) y Cauchy. Cualquier techo de \(D=r-2\mathbb E(dW)\) que sea estrictamente inferior al piso que resulta de esta identidad elimina la caja. También cabe usar la cota \(1-c\) como techo de \(W\) cuando el coeficiente de \(W\) en un dual es positivo y \(d\ge q\). [Dos proyecciones escalares](gate_v13.py) · [Pruebas exactas en cortes de seis grafos](site_anchored_controls.json).

