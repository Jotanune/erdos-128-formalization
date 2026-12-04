# B05 · Reducción por masas exteriores en el corte alto

Sea \(G\) finito, simple y libre de triángulos, con capacidades reales no negativas de suma uno. La energía suma cada arista una vez y \(\beta\) minimiza la energía a cuota física \(1/2\). Para un corte mínimo del mismo grafo escribo \(x=w(X)\le y=w(Y)=1-x\), \(j=E(w_Y)\) e \(i=E(w_X)+j\). Propongo que, si \(i>411/10000\) y algún corte mínimo tiene \(x\in[0,3/8]\cup[23/50,1/2]\), entonces \(\beta<T=489/20000\). Su contrapositiva sitúa a **todos** los cortes mínimos de un candidato de la rama alta en \(3/8<x<23/50\). Eliminar capacidades cero y extender perfiles por cero conserva masas, energía y mínimo de corte. [Obligación](../b03/obligation_high.json) · [Contrato](contract_strategist.md)

## Guardas del mismo corte

BCL 1.2(a), con transferencia ponderada, da \(i\le I=2/47\). Para \(x\le1/3\), la mitad \(w_Y/(2y)\) cuesta a lo sumo \(9I/16=9/376<T\), con holgura \(483/940000\). Para \(1/3\le x\le1/2\), borrar las aristas internas de \(X\) y completar el independiente \(X\) por L04 da \(\beta\le i-j+\psi(x)\) al reintegrar a lo sumo \(i-j\). Por tanto \(\beta\ge T\) fuerza \(j_0=4Ty^2\le j\le j_1=\min(I,I+\psi(x)-T)\). Para \(x\ge23/50\), \(4T(1-x)^2+T-I-\psi_2(x)\) tiene valor \(356991/293750000\) y derivada \(13047/125000\) en \(23/50\), con segunda derivada \(2989/2500\). De ahí \(j_0>j_1\) en todo ese tramo cerrado. Las dos ramas de \(\psi\) coinciden en \(3/8\). [L04 y L07–L10](../../../.aporithm/research/VALIDACION_NUCLEO_02450_20261121/PAQUETE_REVISION_PRIVADA_02450.md) · [Guarda exterior previa](../../PINCH_POINT_AUDIT.md) · [Fracciones exactas](exterior_certificate.json)

## Momento desplazado y raíz inferior

En \(x\in[1/3,3/8]\), defino \(\nu=w_Y/y\), \(p=1/(2y)\), \(q=1-p>0\), \(k=4T\), \(\mu=j/y^2\), \(r=2\mu\), \(s=(j-T)/(y^2q)\), \(\sigma=s-r\). Sea \(d\) el grado en la ley \(\nu\) y \(e\) la masa ponderada de las aristas que inciden en la vecindad del sitio. La ausencia de triángulos y las dos mitades físicas construidas retirando masa permiten \(e\le\mu-k(1-d)^2\) para \(d\le q\) y \(e\le sd\) para \(d\ge q\). Además \(\mathbb E_\nu d=r\) y \(\mathbb E_\nu e=\mathbb E_\nu d^2\). Por tanto, para cualquier \(\eta\ge0\), el integrando \(e-d^2+(r+\eta)(d-r)\) tiene media cero. [Mitades e identidades](../../../.aporithm/research/VALIDACION_NUCLEO_02450_20261121/PAQUETE_REVISION_PRIVADA_02450.md)

Si \(\sigma<0\), entonces \(j<Ty/x\) y \(\mu<c=T/[x_{\min}(1-x_{\min})]\) en una caja de masa con extremo inferior \(x_{\min}\). En la rama \(d\le q\), el máximo de la parábola sobre todos los \(d\) es

\[
A(\mu,\eta)=\mu-k+\frac{(2k+2\mu+\eta)^2}{4(1+k)}-(2\mu+\eta)2\mu.
\]

La derivada de \(A\) en \(\mu\) decrece estrictamente. Cuando \(A'(c,\eta)>0\) y \(A(c,\eta)<0\), toda la rama baja es negativa. En la rama alta el máximo sobre todos los \(d\) es \(r\sigma+(\sigma+\eta)^2/4\), creciente en \(\sigma\ge-r\), pues \(r>0\) y \(s\ge0\). Si \(\eta=0\), \(\sigma<0\) haría negativa también esta rama. Si \(\eta>0\), elegir \(0<\epsilon<\eta\) con \((\eta-\epsilon)^2/4<8T\epsilon\) hace esta rama estrictamente negativa para \(\sigma\le-\epsilon\), porque \(r\ge8T\). Se concluye \(\sigma\ge-\epsilon\), incluidos de inmediato los casos \(\sigma\ge0\). Las cuatro elecciones positivas y sus holguras se comprueban en racionales. [Recinto de momento](replay_lower_root.py) · [Aritmética](exterior_certificate.json)

Con \(\delta=1/2-x\), la guarda anterior se lee \(xj\ge Ty-\epsilon y^2\delta\). Se obtiene \(j-j_0\ge N(x)/x\), donde \(N(x)=y\delta(4T\delta-\epsilon y)\). Cuando el último factor es positivo en el extremo superior de la caja de \(x\), todos los factores de \(N\) son positivos y decrecientes porque \(\epsilon<4T\). Sea \(D(x)=I+\psi_1(x)-T-j_0\), un mayorante del ancho \(j_1-j_0\). Es convexo porque su coeficiente cuadrático es \(3/2-4T>0\). Si \(D_{\max}\le0\), la caja carece de candidatos, ya que \(N(x)/x>0\). Si \(D_{\max}>0\), todo candidato tiene ancho positivo y su \(\zeta=(j-j_0)/(j_1-j_0)\) satisface

\[
\zeta\ge\frac{N(x_{\max})}{x_{\max}D_{\max}},
\qquad D_{\max}=\max\{D(x_{\min}),D(x_{\max})\}.
\]

Si el último factor de \(N\) no es positivo en \(x_{\max}\), el código conserva el intervalo original de \(\zeta\). Sin la guarda se puede representar un ancho cero por cualquier \(\zeta\in[0,1]\). Con la guarda activa ya se probó ancho positivo para todo candidato. [Implementación](replay_lower_root.py)

El árbol archivado a \(49/2000\) aporta sólo la partición de la raíz inferior, 377 eventos y 189 hojas originales. Para el nuevo \(T\) se conserva \(L\in[0,1]\) y se amplía la banda activa al intervalo cerrado \([411/10000,2/47]\) de \(i\) antes de los controles de caja. Cada hoja se paga con desigualdades racionales evaluadas al nuevo \(T\), con bisección suplementaria de profundidad máxima cuatro. El control con el mismo recorte de \(i\), al desactivar sólo el recorte de \(\zeta\), deja tres hojas originales abiertas, empezando en el evento 197799. La réplica con ambas guardas da cero abiertas. No usa un solver. [Réplica](replay_lower_root.py) · [Verificador de campaña](exterior_certificate.py) · [Resultado](exterior_certificate.json)

## Alcance comparado y siguiente prueba

La emisión histórica ya declaró completa esta misma raíz a \(T\), con 5.770 hojas para \(i\in[1/25,2/47]\). La ruta compacta de B05 cubre sólo el tramo alto de \(i\), reconstruye las exclusiones e incorpora ambos extremos externos de masa. El archivo de 5.770 hojas sólo se inspeccionó como antecedente, con SHA verificado y sin ejecutar su lector. B03 paga \(i\le411/10000\) a todo \(x\), y B05 se aplica a \(i>411/10000\). Las guardas para \(x\le1/3\) y \(x\ge23/50\) eran conocidas. [Emisión histórica](../../../.aporithm/research/EMISION_02445_20261121/ACTA_CIERRE.md) · [Cierre B03](../b03/certify_receipt_formalizer.json)

El primer punto para una revisión independiente es la inclusión en las cajas con \(\zeta\) recortada, en particular los casos \(\sigma<0\) y ancho nulo. A continuación se deben examinar los consumidores históricos con el nuevo \(T\) y las cuatro subparticiones suplementarias. La auditoría de la propuesta y la unión licenciada permanecen pendientes. Sigue abierta la prueba al mismo \(T\) en \(i>411/10000\), \(3/8<x<23/50\), incluida la recepción de los prefijos archivados. [Contrato](contract_strategist.md) · [Frontera de masas interiores](upper_frontier.md)

La alternativa de Farkas afín usaría momentos del mismo corte cerca de \((5327/12800,7/16,2/47,237/512)\). Se propone un recinto cerrado de radio \(10^{-7}\) en las cuatro coordenadas, intersectado con la caja física de la raíz alta. La evidencia mínima es un signo estricto uniforme de un dual sobre todos los sitios, con ambas ramas de precio. El falsador barato es el sitio racional de precio \(1/2\) del recibo, que da valor positivo al dual disponible. Sólo se continuaría si un dual distinto supera primero ese sitio y el punto central en el continuo. Presupuesto propuesto para esa alternativa de una llamada de solver con `time_limit=15.0` y una verificación exacta de hasta 22 s. Se descarta la alternativa en este turno porque el dual disponible falla el primer control. [Sonda](upper_frontier.md) · [Falsador exacto](farkas_polynomial_receipt.json)
