# B05 · Revisión adversarial de las masas exteriores

**Dictamen `VALID_WITH_SCOPE` / `survived`.** Para todo grafo finito simple libre de triángulos con capacidades reales no negativas de suma uno y coste mínimo de corte \(i>411/10000\), si **algún** corte mínimo tiene lado menor de masa \(x\in[0,3/8]\cup[23/50,1/2]\), entonces \(\beta<489/20000\). La energía cuenta una vez cada arista y \(\beta\) se toma sobre perfiles físicos de masa exacta \(1/2\). Al contraponer, todos los cortes mínimos de un candidato de la rama alta tienen \(3/8<x<23/50\). No apareció un falsador admisible.

Revisión de `/root/adversary_b5`, independiente de `/root/strategist_b5`. Brief canónico `c6c69ef4ef0df174c7292f7235ff540301fc31c4b4a2387ebb6ebfdbf54fbb23`. La prueba adversarial reconstruye el transporte a cajas, la cota del momento y el recorrido. Usa los consumidores racionales publicados en el archivo, con versiones fijadas, para evaluar las desigualdades heredadas. BCL 1.2(a,b) entra como dependencia externa a través de L05 y la completación por independencia entra por L04. [Evidencia examinada](strategy.md) · [Verificador de campaña](exterior_certificate.py) · [Réplica del estratega](replay_lower_root.py) · [Huellas y recuentos](checks_adversary.json) · [Fundamentos L02–L13](../../../.aporithm/research/VALIDACION_NUCLEO_02450_20261121/PAQUETE_REVISION_PRIVADA_02450.md)

## Dos perfiles puros y signo del momento

Quitar sitios de peso cero preserva las masas de cada corte restringido, su coste y los perfiles admisibles mediante extensión por cero. Fijar el corte mínimo exterior y suponer \(\beta\ge T=489/20000\). Escribir \(j=E(w|_Y)\), \(y=1-x\), \(\nu=w|_Y/y\), \(p=1/(2y)\), \(q=1-p\), \(k=4T\), \(\mu=j/y^2\) y \(r=2\mu\). El perfil proporcional en \(Y\) cuesta \(j/(4y^2)\), de donde \(j\ge4Ty^2\). Borrar las aristas internas de \(X\) conserva la ausencia de triángulos. Completar el independiente \(X\) por L04 y restituir esas aristas añade a lo sumo \(i-j\), por lo que \(j\le\min(I,I+\psi(x)-T)\), con \(I=2/47\).

En \(x\in[1/3,3/8]\), se tiene \(q>0\). Para un sitio \(v\) en \(Y\), sean \(d=\nu(N_Y(v))\) y \(e=\sum_{u\in N_Y(v)}\nu_u d_u\). La vecindad es independiente, así que \(e\) cuenta una vez cada arista incidente. Si \(d\le q\), reescalar \(Y\setminus N_Y(v)\) a cuota relativa \(p\) es legal porque \(p/(1-d)\le1\), con coste relativo \((p/(1-d))^2(\mu-e)\). Si \(d\ge q\), retirar la proporción \(q/d\) de la vecindad también es legal y cuesta en el perfil restante \(\mu-(q/d)e\). En ambos casos la cuota física es \(yp=1/2\), de donde resulta respectivamente \(e\le\mu-k(1-d)^2\) y \(e\le sd\), con \(s=(j-T)/(y^2q)\). En \(d=q\) los perfiles coinciden. La simetría del grafo da \(\mathbb E_\nu e=\mathbb E_\nu d^2\), y el recuento por extremos da \(\mathbb E_\nu d=r\). Por eso \(H=e-d^2+(r+\eta)(d-r)\) tiene media cero.

Con \(\sigma=s-r\), se tiene

\[
\sigma=\frac{xj-Ty}{y^2(1/2-x)}.
\]

Si \(\sigma<0\), entonces \(\mu<T/(xy)\le c=T/[x_{\min}(1-x_{\min})]\) porque \(x(1-x)\) aumenta en la caja. En la rama \(d\le q\), completar el cuadrado en \(d\) da el mayorante \(A(\mu,\eta)\) de la estrategia. La forma expandida de \(4(1+k)A\) es

\[
-(12+16k)\mu^2+[4+12k-(4+8k)\eta]\mu+\eta^2+4k\eta-4k.
\]

Tiene derivada decreciente. Si en \(c\) el valor es negativo y la derivada positiva, el valor es negativo para toda \(\mu\le c\). El control usa ambas condiciones estrictas y renuncia al recorte si ninguna elección de \(\eta\) las satisface.

En la rama \(d\ge q\), el mayorante de \(H\) es el máximo sobre todos los \(d\) de \(-(d-r)^2+(\sigma+\eta)(d-r)+r\sigma\), que vale \(r\sigma+(\sigma+\eta)^2/4\). Como \(j\ge4Ty^2\ge T\), se tiene \(s\ge0\) y \(\sigma\ge-r\). La derivada en \(\sigma\) de ese máximo es \(r+(\sigma+\eta)/2\ge(r+\eta)/2>0\). Para \(\eta=0\), cualquier \(\sigma<0\) da un máximo negativo, pues \(\sigma(r+\sigma/4)<0\). Para \(\eta>0\), si \(\sigma\le-\epsilon\), el máximo es a lo sumo \(-8T\epsilon+(\eta-\epsilon)^2/4<0\), ya que \(r\ge8T\). En ambos casos todos los sitios tendrían \(H<0\), imposible por su media. El recorte emplea la consecuencia débil \(\sigma\ge-\epsilon\), que incluye también \(\sigma\ge0\).

## División por un ancho positivo y extremos cerrados

Poniendo \(\delta=1/2-x\), de \(\sigma\ge-\epsilon\) resulta \(xj\ge Ty-\epsilon y^2\delta\). Restar \(xj_0=4Txy^2\) da \(x(j-j_0)\ge y\delta(k\delta-\epsilon y)\) usando \(1-4xy=4\delta^2\). Si en \(x_{\max}\) el factor \(k\delta-\epsilon y\) es positivo, lo es en toda la caja. Su pendiente es \(\epsilon-k<0\), y \(y,\delta>0\) también decrecen. El producto \(N=y\delta(k\delta-\epsilon y)\) tiene entonces su mínimo en \(x_{\max}\). Si el control del factor falla se conserva el intervalo original.

El ancho real \(j_1-j_0\) es a lo sumo \(D(x)=I+\psi_1(x)-T-4T(1-x)^2\). La convexidad de \(D\), de coeficiente cuadrático \(3/2-4T>0\), da \(D(x)\le D_{\max}\) tomando los dos extremos. Para un candidato, \(j_1-j_0\ge j-j_0\ge N(x)/x>0\). Por ello \(D_{\max}\le0\) excluye la caja y, cuando \(D_{\max}>0\), se obtiene \(\zeta\ge N(x_{\max})/(x_{\max}D_{\max})\). Si la guarda no actúa y el ancho real vale cero, todo \(\zeta\in[0,1]\) representa el mismo \(j\). El rechazo por el extremo superior de \(\zeta\) requiere desigualdad estricta, así que se conserva el punto cuando ambos extremos coinciden. El control racional `197782` conserva la igualdad en `269015450624/354964315155` con \(\eta=1/100\). [Comprobación reproducible](checks_adversary.json)

En \(x\le1/3\), el perfil proporcional en \(Y\) cuesta a lo sumo \(9I/16=9/376\), con margen \(483/940000\) frente a \(T\). En \(a=23/50\), la diferencia \(4T(1-x)^2+T-I-\psi_2(x)\) se escribe, con \(t=x-a\ge0\), como

\[
\frac{356991}{293750000}+\frac{13047}{125000}t+\frac{2989}{5000}t^2.
\]

Es estrictamente positiva en toda \([23/50,1/2]\), incluso en los dos extremos. La raíz inferior se verifica en \([1/3,3/8]\) con intervalos cerrados y las dos fórmulas de \(\psi\) coinciden en \(3/8\). Así entran \(x=3/8\) y \(x=23/50\) en la conclusión exterior.

## Consumo racional al umbral nuevo

La réplica propia lee la geometría del certificado a \(49/2000\), recorre los primeros `197771` eventos sólo por su aridad y reconstruye los `377` eventos del subárbol inferior. Cada bisección produce dos hijos cerrados cuyo punto medio común queda cubierto. El recorrido recursivo termina sin eventos sobrantes, con `189` hojas originales. Se intersecta cada caja con \(i\in[411/10000,2/47]\), incluyendo el extremo inferior en la cobertura. El enunciado mantiene el corte alto estricto. Una caja enteramente en \(i\le411/10000\) puede omitirse bajo el enunciado de B05 y queda cubierta por B03 para la futura unión. Se mantiene \(L\in[0,1]\) y se conserva el corte de origen. [Recibo B03](../b03/certify_receipt_formalizer.json)

Las razones de hoja se calculan a \(489/20000\) después de recomputar \(j_0,j_1,k,T-i+j\) con ese umbral y los intervalos activos. `old.sign` recibe extremo superior e inferior del mismo coste \(i\) e intervalo de \(L\). El techo de densidad \(E(w)\le3197/20000\) usado por los consumidores es válido por BCL 1.2(b) ya que \(i>1/25\). Las guardas de independencia \(\alpha<3/8\) y, para el consumidor directo, \(\alpha<A_T\) subsisten por L04, con \(A_T\) vuelto a calcular, pues \(3/128<T<1/32\). La opción de usar \(i_{\max}\) para el precio debilita la cota inferior de compra, y el consumidor conserva la banda real de costes. El refinamiento de coste y cruce se invoca únicamente si se dispone de \(L\in[0,1]\) y exige excluir todos los hijos. Los predicados de exclusión conservan sus guardas y los signos estrictos de la comparación energética. [Consumidor de mínimo común](../../../.aporithm/research/COTA_GLOBAL_0249/verificar_minimo_comun.py) · [Consumidor directo](../../../.aporithm/research/COTA_GLOBAL_0249/momentos_conjuntos.py) · [Dominio de sus desigualdades](../../../.aporithm/research/COTA_GLOBAL_0249/PRECIO_Y_GRADO_CONJUNTOS.md)

Con recorte se cierran las `189` hojas originales. La comprobación de la geometría suplementaria localiza cuatro reparaciones, `198118`, `198121`, `198127` y `198139`, cada una con una sola bisección adicional y ambos hijos certificados. En este subárbol se consumen desigualdades directas y refinamientos, con cero duales archivados y cero parametrizaciones centradas. Al desactivar sólo el recorte de \(\zeta\) quedan abiertas `197799`, `197820` y `197844`, con el mismo umbral, la misma banda de coste y profundidad suplementaria máxima cuatro. Son cajas sin exclusión por dicho control. El brief conserva el zoológico fijo de `49/2000`. El recibo deductivo registra cero evaluaciones y las pruebas de este turno son continuas sobre cajas, con `Fraction` y sin solver. La réplica con los controles se limitó a 9 s y completó en menos de 2 s. [Réplica](adversary_replay.py) · [Recuentos y reparaciones](checks_adversary.json) · [Tiempos](compute.jsonl)

## Precisiones de alcance

- `lower_root.box` en el recibo del estratega muestra la caja geométrica de origen con \(i\in[1/25,2/47]\). La frase «se amplía la banda activa» de `strategy.md` describe en realidad la intersección con \([411/10000,2/47]\). La réplica adversarial declara explícitamente esa caja activa.
- La raíz inferior de `5770` hojas a \(489/20000\) figura como emitida para la banda completa anterior. La campaña comprueba su SHA, umbral y metadatos como antecedente, y usa la ruta compacta para el corte alto. El aporte de B05 es esta réplica compacta, con el recorte demostrado, y su enlace a las guardas exteriores. [Acta histórica](../../../.aporithm/research/EMISION_02445_20261121/ACTA_CIERRE.md)
- `scope=universal` califica la cuantificación sobre grafos de la implicación de reducción. Siguen pendientes la cobertura en \(i>411/10000,\ 3/8<x<23/50\), su recepción y la unión licenciada. La aceptación de la cota universal permanece pendiente.
