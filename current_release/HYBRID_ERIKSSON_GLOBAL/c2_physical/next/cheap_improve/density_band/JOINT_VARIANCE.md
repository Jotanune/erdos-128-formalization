# Varianza del grado mediante precios simultáneos de sitio

Trabajamos en las hipótesis y con la notación de la [prueba física](PHYSICAL_SITE_PRICES.md). Fijemos números racionales \(t,z,\lambda\ge0\), \(b\in\mathbb R\). Sean \(L\) un techo para \(\mathbb E W\) y \(D\) un techo para \(r-2\mathbb E(dW)\). Se tiene
\[
 V \le tL-z(r-D)/2-r^2+
 \sup_{0\le d\le\delta/(2y)}
  [d^2+(zd-t)W_{t,z}(d)+\lambda(U(d)-d^2)-b(d-r)] .
\]
Si \(zd\ge t\), usamos \(W_{t,z}(d)=\delta/x-(y/x)d\). Si \(zd<t\), usamos \(W_{t,z}(d)=(y/x)d\). El término \(U(d)\) tiene los dos tramos de la compra física dentro de \(Y\). Para demostrar la desigualdad se suman los términos de esperanza nula \(\lambda(e-d^2)-b(d-r)\), se acota superiormente el integrando del supremo y se usa \(z\ge0\) para introducir el piso de \(\mathbb E dW\). El signo de \(b\) es libre. [Lema de integración en una ley finita](../JointVariancePrice.lean).

Aislamos los cuatro tramos según \(d\le q\) y \(zd\le t\). El primer verificador usa la fórmula de los coeficientes cuadráticos. El segundo evalúa los extremos y el punto medio para reconstruir y maximizar la cuadrática con una parametrización afín. Se conservan sólo precios racionales. Un techo negativo elimina la celda. Un techo positivo mejor que el anterior vuelve a introducirse en el corte sesgado, la compra anclada y la comprobación de covarianza. El precio usa el techo de \(D\) anterior a esa nueva evaluación, así que las implicaciones son sucesivas. [Cálculo primario](joint_variance_first.py) · [Segundo cálculo](joint_variance_second.py) · [Controles físicos](site_controls_variance_prices.json).

En el punto \((T,I,\rho_+,x,f)=(119/5000,1/25,49019/160000,1189/3000,29/40)\), el procedimiento antiguo dejaba un exceso de coste superior a \(10^{-3}\). La desigualdad exhibe un techo negativo para \(V\) en esa celda puntual. Otros puntos de la banda requieren un techo positivo más fino y siguen abiertos al aplicar el mismo procedimiento a \(I=1/25\). [Precios propuestos y diagnósticos puntuales](variance_price_bank.json).

