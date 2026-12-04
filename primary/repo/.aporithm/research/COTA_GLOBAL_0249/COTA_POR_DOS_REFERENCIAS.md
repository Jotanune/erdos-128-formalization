# Una cota universal mediante dos referencias de un corte óptimo

**Teorema.** Para todo grafo finito simple sin triángulos con pesos positivos de suma uno, existe una mitad física de energía estrictamente menor que \(31/1250=0,0248\). Cada arista se cuenta una vez. El certificado emplea desigualdades estrictas sobre cajas cerradas, incluso para capacidades reales. Las entradas externas son las cotas de corte de BCL 2(a),(b) y la completación por independencia de Razborov y CD1 §8. [BCL](https://arxiv.org/abs/2103.14179) · [Razborov](https://arxiv.org/abs/2104.09406) · [reducciones 69–72](../../../Investigacion_Posterior/COTA_UNIVERSAL_Y_PRECIOS.tex).

## Reducción al mismo corte

Supongamos \(\beta\ge T=31/1250\). Un corte mínimo de bipartización tiene clases \(X,Y\), masas \(x\le y=1-x\), energías internas \(a,j\), coste \(i=a+j\le I=2/47\) y coste cruzado \(C_{XY}\). Por completación de una independiente se tiene \(\beta\le\psi(\alpha)\) si la independencia máxima tiene masa \(\alpha\ge1/3\), con \(\psi(v)=3v^2/2-5v/4+9/32\) hasta \(3/8\) y \(\psi(v)=v(1/2-v)/2\) hasta \(1/2\). Una independiente mayor ya contiene una mitad. Así \(\alpha<3/8\), pues \(T>3/128\). Borrar las aristas de \(X\), completar y restaurar da \(j\le i+\psi(x)-T\) para \(x\ge1/3\).

Usamos \(\nu=w_Y/y,\ \pi=w_X/x,\ p=1/(2y),\ q=1-p,\ h=x/y,\ k=4T,\ \mu=j/y^2,\ r=2\mu\). El grado en \(Y\) respecto de \(\nu\) es \(d_v\) y \(e_v=\int_{N_Y(v)}d\,d\nu\). Se tiene \(\mathbb E d=r,\ \mathbb E e=\mathbb E d^2\). Se excluye \(x\le1/3\) por \(9I/16<T\), y \(x=1/2\) por \(i/2<T\). Poniendo \(s=(\mu-kp^2)/q\), las mitades apoyadas en \(Y\) implican \(e_v\le\mu-k(1-d_v)^2\) si \(d_v\le q\) y \(e_v\le s d_v\) si \(d_v\ge q\). Son los perfiles que llenan proporcionalmente el exterior de una vecindad o retiran la cuota \(q\) dentro de ella.

El lema 70.1 da \(jh\ge T\) si \(\mu-k+(k+\mu)^2/(1+k)<r^2\). El verificador comprueba su guarda en los dos tramos de \(\psi\), con \(\mu\in[k,\min(I,I+\psi(x)-T)/y^2]\). En consecuencia \(T\le x(i+\psi(x))\). La convexidad en \([1/3,3/8]\) y el signo de la derivada en \([43/100,1/2]\), con el valor de sus extremos, dejan \(3/8<x<43/100\). Aquí y en el código, \(0,43=43/100\). Para \(\varepsilon=1/42\) el mismo cálculo con \(J_0=1/[25(1-\varepsilon)^2]\) excluye \(i\le J_0\), usando los cuatro coeficientes de Bernstein del cúbico en cada uno de 64 subintervalos. El lema de interpolación de BCL del respaldo da \(E(w)\le P=(3197/10000-\varepsilon^2/2)/(2(1-\varepsilon^2))=1408627/8815000\). Sólo \(E(w)\) se transfiere de esa reponderación. [Prueba del lema](CERTIFICADO_024889/PRUEBA_RESPALDO.md).

## Momentos y una mitad centrada

El campo físico es \(c^0_v=w(N_X(v))/y\). En una arista \(uv\) de \(Y\) se cumple \(c^0_u+c^0_v\le h\). La optimalidad del corte da \(c^0_v\ge d_v\). Como \(P>3I\), 71.1 permite rebajar \(c^0\) a \(d\le c\le c^0\) con \(\mathbb E c\le C_0=(P-I)/y^2\) y \(\mathbb E(c^0-c)\le(I-i)/y^2\). Para toda compra \(g\) en \(Y\) de cuota relativa \(q\), \(E_\nu(g)+\mathbb E(cg)\ge tq\) con \(t=(T-I+j)/(y^2q)\). Esto procede de llenar \(X\) y comprar en \(Y\) en el original. Poner \(z_v=\int_{N_Y(v)}c\,d\nu\), \(C=(C_0+\mu-t-kp^2)/p\). De 71, eligiendo la vecindad si \(d\ge q\) y completándola si \(d<q\),
\[
 d(h-c)\ge z_v\ge td-C_+(q-d)_+,\qquad \mathbb E z=\mathbb E(dc).
\]
Escribimos \(D=x(I+\psi(x))-T,\ Z=jh-T=\xi D/y,\ 0\le\xi\le1,\ \sigma=s-r,\ \delta=h/2-t,\ c_b=C_0-h/2\). Se tiene \(\sigma=Z/(y^2q),\ \delta=(1-\xi)D/(xy^2q),\ \mu=(T+Z)/(xy)\). En particular \(\sigma,\delta\ge0\).

Con \(n=\mathbb E(q-d)_+\), \(V=\operatorname{Var}(d)\), \(B=(s-2kp)_+\), las dos cotas para \(e\) dan \(V\le r\sigma+Bn\). En la rama \(d<q\) la diferencia de la parábola respecto a \(sd\) es \((s-2kp)(q-d)-k(q-d)^2\). Por Cauchy aplicado a \(|d-q|\), \(4n(n+r-q)\le V\). La bisección racional del verificador obtiene un extremo superior de \(n\). En lo sucesivo se pueden sustituir \(n,V\) por las cotas superiores indicadas.

Para cada \(b\in X\), sean \(S_b=N_Y(b)\), \(s_b=\nu(S_b)\), \(\ell_b=\int_{S_b}d\,d\nu\), \(J_b=\mu-\ell_b\). \(S_b\) es independiente y \(J_b\) es la energía en \(Y\setminus S_b\). Fubini da
\[
 \mathbb E_\pi J_b=\mu-\mathbb E_\nu(d c^0)/h
 \ \le\ J=(r\delta+C_+ n)/h .
\]
Como \(\mathbb E_\pi(1-s_b)\ge D_0=1-(P-J_0)/(xy)\), con \(D_0>0\) hay una raíz con \(J_b/(1-s_b)\le J/D_0\). Cada denominador es positivo por independencia. Para \(d_{\max}=\max(q,h/2+\delta)\) vale \(d\le d_{\max}\), pues si \(d\ge q\) con \(d>0\), \(c\le h-t\). Si \(\mu-q d_{\max}>J/D_0\), la raíz elegida cumple \(s_b>q\). Además \(1-s_b\ge q\) por \(ys_b<3/8<1/2\). Comprar \(q/s_b\) de \(S_b\) con probabilidad \(s_b\), o \(q/(1-s_b)\) del complemento con probabilidad \(1-s_b\), da en cada realización la cuota \(q\) y baricentro \(q\). Su energía media local es \(q^2J_b/(1-s_b)\). Por tanto
\[
 t-C_0\le qJ/D_0. \tag{1}
\]

## Un corte con dos referencias

Escribimos \(S_{bv}=2{\bf1}_{bv\in E}-1\) para \(b\in X,v\in Y\), \(m_b=\mathbb E_v S_{bv}\), \(h_v=\mathbb E_b S_{bv}\), \(K_{uv}=\mathbb E_b S_{bu}S_{bv}\), \(H_{ab}=\mathbb E_v S_{av}S_{bv}\). Las trazas y normas de operadores en \(Y\) incorporan \(\nu\) y las de \(X\) incorporan \(\pi\). En particular \(\operatorname{Tr}K^2=\mathbb E H_{ab}^2\). Para una arista \(uv\) en \(Y\), \(K_{uv}=-1+2p_{uv}\), con \(p_{uv}=\mathbb P_b(bu,bv\notin E)\); por disjunción, \(\mathbb E_{u,v}A^Y_{uv}p_{uv}=2\mathbb E_b J_b\le2J\).

Fijar una raíz con \(J_b\le J\). La matriz \(B_Y\) de aristas de \(Y\) entre \(S_b\) y su complemento es bipartita. Su masa orientada \(r_B\) satisface \(r_B\ge r-2J\). Por simetría del espectro de la matriz bipartita, su parte negativa tiene norma de Hilbert–Schmidt al cuadrado \(r_B/2\). Como \(K\) es semidefinida positiva, Cauchy–Schwarz da
\[
 r_B-4J\le-\operatorname{Tr}(B_Y K)
 \le \|(B_Y)_-\|_{\rm HS}\,\|K\|_{\rm HS}.
\]
Si \(r>6J\), resulta \(\operatorname{Tr}K^2\ge 2(r-6J)^2/(r-2J)\) por monotonía en \(r_B\).

Elegir independientemente \(b\sim\pi,\ u\sim\nu\). Dar a \(v\in Y\) el signo \(S_{bv}\) y a \(e\in X\) el signo \(-S_{bu}S_{eu}\). Es un corte del grafo original para cada par de referencias. Poniendo \(d_X(e)=w(N_X(e))\), la esperanza de su coste es
\[
 a-G_X + y^2\mathbb E_b J_b + C_{XY}/2
 -\frac{xy}{4}\left(\operatorname{Tr}K^2+\mathbb E_{b,e}m_b H_{be}\right),
 \qquad G_X=\sum_{e\in X}w_e d_X(e)s_e .
\]
En \(X\) las vecindades en \(Y\) de dos extremos de una arista son disjuntas. En el cruce la identidad sale de sustituir \({\bf1}_{ev\in E}=(1+S_{ev})/2\) y promediar el producto de signos. El mínimo \(a+j\) acota por debajo esta misma esperanza.

Para completar con escalares, \(\sqrt V\) se acota hacia arriba. De \(r m_b=-2J_b-\int S_{bv}(d_v-r)d\nu(v)\) se deduce \(\mathbb E|m_b|\le M=\min(1,(2J+\sqrt V)/r)\). Integrando primero en \(e\) se obtiene \(|\mathbb E m_bH_{be}|\le M\mathbb E|h_v|\). Sea \(A=\mathbb E_v(h_v)_+\), \(L=C_{XY}/(xy)\). Entonces \(\mathbb E|h_v|=2A+1-2L\). Para acotar \(A\), en \(d\ge q\) usar \(c\le h-t\). Si \(d<q\), la cota de \(z\) da
\[
 (c-(h-t))_+\le\min(t,C_+(q-d)/d)\le(C_++t)(q-d)/q .
\]
En \(d=0\) se usa \(c\le h\). La desigualdad final se obtiene distinguiendo \(d\le q C_+/(C_++t)\) y su complemento. Añadir el coste medio de \(c^0-c\). También se puede acotar la probabilidad de \(d<q\) por \(V/[V+(r-q)^2]\) cuando \(r>q\) mediante Cantelli. Se usa la menor de ambas estimaciones.

La optimalidad del corte y \(\alpha<3/8\) dan \(d_X(e)\le y s_e\) y \(d_X(e)<3/16\). Por Cauchy, y luego usando la relación entre \(m_e,J_e\),
\[
 G_X\ge \max\left(0,\frac{4a^2}{xy},a-\frac{3xM}{32},
              a(1-\sqrt V/r)-\frac{3xJ}{16r}\right).
\]
El término con factor negativo se puede omitir. En las cotas inferiores se emplea \(i\ge i_0=\max(J_0,T/x-\psi(x),T+j-\psi(x))\), \(a\ge\max(0,i_0-j)\), y \(L\le(P-i_0)/(xy)\). Así la minimalidad del corte implica
\[
 \frac{2(r-6J)^2}{r-2J}\le
 2L(1-M)+M(1+2A)-\frac{4(\mu-J)}h-\frac{4G_X}{xy}. \tag{2}
\]
Se puede usar también \(\mathbb E|h_v|\le\min(1,2A+M)\). La cota de momentos empleada de forma opcional por el programa se deduce de \(\operatorname{Cov}(d,c)\le V+(h-t-r)_+\sqrt V/2\) si \(r\ge q\), ya que \(c-d\ge0\) y \(c\le h-t\) para \(d\ge r\).

## Certificación

Ejecutar desde esta carpeta con Python 3.10 o posterior y sin optimización de aserciones:

~~~text
python -B verificar_cota_dos_referencias.py 0.0248
~~~

Se recorre el rectángulo cerrado \([3/8,43/100]\times[0,1]\) por bisecciones racionales de ambos parámetros. Después de imponer \(D\ge0\), se calculan intervalos exteriores, usando Bernstein para el cúbico \(D\). A este umbral, 28 hojas contradicen (1) y 35 contradicen la cota de corte, a profundidad máxima 8. Cada hoja se comprueba mediante un signo estricto. Se han eliminado todos los grafos con \(\beta\ge T\). [Verificador](verificar_cota_dos_referencias.py).

