# Dominio de la compra hasta \(i=2/47\)

Para \(19/800\le T<3/125\), supóngase \(\beta\ge T\), \(i\le I\le2/47\), y usemos las notaciones del [argumento general](../CHEAP_IMPROVED.md). Las dos compras dentro de \(Y\) que controlan \(e(v)\) sólo requieren \(1/2<y\le1\), con \(0<q=(1/2-x)/y<1\). Si \(x=1/2\), una de las dos orillas cuesta a lo sumo \(I/2<T\). Si \(x=0\), la media compra proporcional cuesta a lo sumo \(I/4<T\).

En \(0<x\le1/3\), tenemos \(r=2\mu\), \(\mu=j/y^2\le9I/4\le9/94\) y \(\sigma=(xj-Ty)/(y^2(1/2-x))<0\), ya que \(I<2T\). Sea \(K=4T\). El polinomio \(N_K(m)=-(3+4K)m^2+(1+3K)m-K\) es estrictamente creciente hasta \(9/94\) y su valor en ese extremo es negativo. Ambos signos se verifican en el umbral exacto de cada corrida. Sobre \(d\le q\), al completar el cuadrado se obtiene
\[
 e-d^2+r(d-r)\le N_K(\mu)/(1+K)<0.
\]
En \(d>q\) se tiene \(e-d^2+r(d-r)\le \sigma d-(d-r)^2<0\). Ambas conclusiones contradicen \(\mathbb E(e-d^2)=\mathbb E(d-r)=0\).

En \(1/3\le x<1/2\) es válida la restauración de la monografía, con la fórmula unificada
\[
 \psi(x)=x(1/2-x)/2+2(3/8-x)_+^2 .
\]
En la rama \(\sigma\ge0\), \(\Phi=x(I+\psi)-T\ge0\) y \(\lambda=I+\psi-T-j=f\Phi/x\) para \(0\le f\le1\). Frente a la fórmula de \(x\ge3/8\), a \(\Phi\) se añaden \(2x(3/8-x)_+^2\), y al piso \(c=(T-I+j)/(xk)\) se añaden \(2(3/8-x)_+^2/(xk)\), ambos con signo positivo. En \([49/100,1/2]\), \(x(I+\psi)-T\) decrece pues su derivada es \(I+x/2-3x^2/2<0\). Cada corrida verifica el signo negativo en \(49/100\).

Así la malla de la rama positiva cubre tanto \([1/3,3/8]\) como \([3/8,49/100]\), y el verificador de la rama negativa recorre \([1/3,1/2]\) con las dos piezas de \(\psi\). Esta deducción extiende el **dominio del test**. Cada piso efectivo en una banda de \(\rho\) requiere su propio recibo de cobertura. [Verificador primario](gate_v10.py) · [Segundo verificador](check_v10.py).

