# Un emparejamiento inducido, nueve firmas y una compra en el antivecindario

Para un grafo simple finito sin triángulos con pesos no negativos de suma uno, sea $E(H)$ la suma de $w_iw_j$ sobre sus aristas **sin ordenar**, $P=E(G)$ y $\rho=2P$. Una compra física es $0\le f_i\le w_i$ con $\sum_i f_i=1/2$. Su coste es $\sum_{ij\in E} f_i f_j$ y su mínimo es $\beta$.

## Precio óptimo con cuatro firmas

Fijemos las dos aristas inducidas $03,12$. Las cuatro intersecciones de vecindades de Eriksson forman dos bloques sin comunicación, $U_{01}$ con $U_{32}$ y $U_{02}$ con $U_{31}$. Sus lados son independientes. Sean $m_j\ge n_j$ las masas de los lados de cada bloque y $c_j$ su energía de cruce. Una compra proporcional de masas absolutas $x,y$ en los dos lados de un bloque cuesta $c_jxy/(m_j n_j)$ si ambas capacidades son positivas. Para una cuota $t=x+y$, las desigualdades
$$xy-m_j(t-m_j)=(m_j-x)(m_j-y)\ge0,\qquad xy\ge0$$
dan el mínimo exacto $(c_j/n_j)(t-m_j)_+$. Se alcanza llenando primero el lado mayor. Si $n_j=0$, también $c_j=0$. Todas las cuotas admisibles del bloque son gratuitas y se omite su precio. Si ambos lados son vacíos la única cuota es cero.

Sea $q\in[0,w(U)]$. Las dos compras gratuitas pueden hacer cualquier cuota hasta $M'=m_1+m_2$. En $q>M'$ queden $h=q-M'$ y dos capacidades secundarias $n_j$. Ordenadas por precio $\gamma_1\le\gamma_2$, el valor exacto es
$$\gamma_1\min(h,n_1)+\gamma_2\max(0,h-n_1).$$
Si sólo hay un lado secundario basta su precio por $h$. Los empates y $q=w(U)$ están incluidos. Mover una unidad hacia el lado disponible de menor precio baja el coste en $\gamma_2-\gamma_1$. La optimización simultánea incluye las cuatro orientaciones. Para $q=1/2$, $w(U)\ge1/2$, devuelve una cota para $\beta$. La compra en el resto del grafo puede mejorarla. El complemento de cualquier mitad ensayada es admisible y se puede elegir la menor energía.

El precio domina la construcción agregada $(1-u)(c_1+c_2)/u$, $u=w(U)$. En $h>0$, comprar la misma fracción en ambos lados menores cuesta $h(c_1+c_2)/(u-M')$. Se tiene $h/(u-M')\le (1-u)/u$ porque $(u-1/2)(2M'-u)\ge0$. Las degeneraciones con $u=M'$ o $h\le0$ se resuelven gratis. El testigo de ocho vértices almacenado tiene $u=11/21$, $c_1+c_2=31/882$, precio óptimo $55/1764<155/4851$ para la construcción agregada. La comparación estricta mide dos construcciones en una raíz. [Verificador y reconstrucción del testigo](verify_structural.py) · [Cuotas y precios exactos](physical_receipt.json)

## Nueve firmas y optimización exacta

Los dígitos 0,1,2 designan respectivamente ningún extremo, el primer extremo y el segundo extremo, primero en la arista $03$ y después en $12$. Dos firmas admiten incidencia si y sólo si carecen de un mismo dígito **no nulo** en la misma coordenada. Compartirlo crea un triángulo. Recíprocamente, añadir al emparejamiento dos sitios nuevos con las firmas elegidas y la arista entre ellos da un grafo sin triángulos para cada par permitido. La suficiencia es individual por par. Una colección de incidencias puede formar un triángulo entre tres sitios nuevos.

| Firma | 00 | 01 | 02 | 10 | 11 | 12 | 20 | 21 | 22 |
|---|---|---|---|---|---|---|---|---|---|
| 00 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 |
| 01 | 1 | 0 | 1 | 1 | 0 | 1 | 1 | 0 | 1 |
| 02 | 1 | 1 | 0 | 1 | 1 | 0 | 1 | 1 | 0 |
| 10 | 1 | 1 | 1 | 0 | 0 | 0 | 1 | 1 | 1 |
| 11 | 1 | 0 | 1 | 0 | 0 | 0 | 1 | 0 | 1 |
| 12 | 1 | 1 | 0 | 0 | 0 | 0 | 1 | 1 | 0 |
| 20 | 1 | 1 | 1 | 1 | 1 | 1 | 0 | 0 | 0 |
| 21 | 1 | 0 | 1 | 1 | 0 | 1 | 0 | 0 | 0 |
| 22 | 1 | 1 | 0 | 1 | 1 | 0 | 0 | 0 | 0 |

El objetivo sobre fracciones de ocupación $z_i$ es $\sum_{i\le j}e_{ij}z_i z_j$. Fijada la masa comprada en 00, desplazar masa entre dos clases parciales distintas restantes da una cuadrática cóncava, porque ambas clases son independientes. Uno de los extremos del segmento mejora o iguala el coste. Así basta enumerar una clase pivote $j\ne00$ y el subconjunto de las otras siete que se llenan completamente. Si quedan $h$ unidades para 00 y $j$, se minimiza una cuadrática univariada en $[\max(0,h-w_j),\min(w_{00},h)]$ mediante sus dos extremos y su punto crítico interior cuando es convexa. Los ceros se eliminan antes de dividir. Para masas y energías racionales se obtiene exactamente una compra racional. La reducción a una clase pivote es la Proposición B.4 del proyecto. Allí consta la barrera $B_4(\mathrm{HS})=1319/61250>1/50$ para esta política. [Optimizador](signatures.py) · [Auditoría del antecedente](../../.aporithm/research/SELECTORES_GLOBALES_FIRMAS_150_20261121/AUDITORIA.md)

Para completar una política se puede comprar 00 según la ley centrada B04 a la cuota elegida $p$. Por linealidad de los cruces, ambas mitades ahorran en esperanza la misma cantidad. Definiendo $g(p)=[p^2e_{00}-(163/500)p^3 w_{00}^2]_+$, se obtiene $\beta\le\min(E(f),E(w-f))-\max(g(p),g(1-p))$. Se puede elegir primero qué mitad centrar y después qué cota de esperanza usar. En los 14 controles ponderados hubo 24 mejoras estrictas frente a la energía de las compras devueltas por el optimizador, contando raíces y la elección de complemento. [Ley B04](../../nexus_bound/cycles/b04/audit.md) · [Controles](physical_receipt.json)

Para orientar aleatoriamente ambos bloques, sean $p,q$ las probabilidades de invertir cada uno. Las cuatro probabilidades para 00,01,10,11 son $1-p-q+z,q-z,p-z,z$, donde $\max(0,p+q-1)\le z\le\min(p,q)$. Cada orientación con probabilidad positiva debe completarse a masa exactamente $1/2$. Para cuatro políticas fijadas el precio esperado es afín en $z$. Basta elegir el extremo determinado por el signo de $C_{00}-C_{01}-C_{10}+C_{11}$. Si se pide además baricentro prefijado en cada sitio, hay que intersectar ese intervalo con las ecuaciones lineales del baricentro. La sola condición de cuota media resulta insuficiente.

## Una desigualdad híbrida de seis sitios

Fijemos la primera arista $uv=03$ y la segunda $st=12$ en el antivecindario común $R=V\setminus(N(u)\cup N(v))$. Escribimos $A=N(u),B=N(v)$, orientando $w(A)\ge w(B)$, y $c_{03}=E(A,B)$. Sean $S=R\cap N(s),H=R\cap N(t)$, de masas $a,d$, con $c=E(S,H)$ contado una sola vez. Ambas clases son independientes y disjuntas. Supongamos un máximo grado ponderado $\Delta\le M<1/2$, con $M>0$. Ponemos $r=w(R)>0$, $z=(1/2-w(A))/r$. Entonces
$$z_0=(1/2-M)/(1-M)\le z\le1/2.$$
En efecto, $r\le1-w(A)$ y $(1/2-x)/(1-x)$ decrece en $x<1$. El extremo superior equivale a $w(A)\ge w(B)$. Se puede usar $M=2/5$ en el régimen de contraejemplo $\beta\ge489/20000>1/50$ por el teorema externo de independencia citado en C060. Los demás dominios requieren justificar el máximo grado correspondiente.

Sobre $R$, cambie la fracción base $z$ por $z+h d$ en $S$ y $z-h a$ en $H$. La masa total se conserva en cada realización. Para $a,d>0$ vale $h\in[-h_-,h_+]$, donde $h_+=\min((1-z)/d,z/a)$ y $h_-=\min(z/d,(1-z)/a)$. Un sorteo de media cero en los dos extremos tiene varianza $h_+h_-$, máxima porque $(h_+-h)(h+h_-)\ge0$. Los cruces con las demás clases conservan su media. La energía interna esperada de $R$ es $z^2 E(R)-G$, con
$$G=a d c\,h_+h_- = c\min\{z^2,(1-z)^2,z(1-z)\min(a,d)/\max(a,d)\}.$$
Para clase vacía ponemos $G=0$. El complemento ahorra el mismo $G$. La mitad $A+f_R$ tiene, en esperanza, coste $z E(A,R)+z^2 E(R)-G$. La otra mitad cuesta $(1-z)E(B,R)+(1-z)^2E(R)-G$. Ponderarlas con $1-z,z$, respectivamente, demuestra **para cada raíz**
$$\beta\le z(1-z)(P-c_{03})-G \le (P-c_{03})/4-G.$$
La orientación de la primera arista afecta a la construcción. Las cotas escritas son simétricas al intercambiar sus extremos.

Como $c\le ad$ y $a,d\le M$, se tiene $\min(a,d)/\max(a,d)\ge c/M^2$. Con $K=z_0(1-z_0)/M^2$, se deduce $G\ge\min(z_0^2 c,Kc^2)$. Para cualquier $\kappa\ge0$ con $2K\kappa\le z_0^2$, el cuadrado $(c-\kappa)^2$ y la cota de pendiente dan $G\ge K(2\kappa c-\kappa^2)$. Así queda una fila de orden seis, válida punto a punto:
$$P-c_{03}-4\beta-4K(2\kappa c-\kappa^2)\ge0.$$
Para $M=2/5$, $z_0=1/6$, $K=125/144$, $0\le\kappa\le2/125$. La orientación de $st$ permite contar sólo el orden $S,H$ para $c$. La energía $P$ lleva factor $1/2$ respecto de la probabilidad de arista. Se puede multiplicar por el indicador de matching y por cualquiera de los 16 patrones de colores **de las cuatro raíces**. Las muestras libres deben conservar la ley iid original. Las tablas inyectivas sobre cada tipo de tamaño seis u ocho son coeficientes condicionales de la expansión iid, también para pesos atómicos. [Tablas y normalización](moment6.json) · [16 patrones sobre 1.031 tipos](order6_colored.npy) · [Recuento independiente](six_receipt.json)

Hay además una fila de orden ocho para la misma compra. La transferencia simétrica $h=\pm z_0/M$ es legal y ahorra $(z_0/M)^2ad c$. Una segunda fila parte de la mitad plana $w/2$ sobre todo $G$. Empareja las firmas $11$ con $22$, $12$ con $21$, $10$ con $20$ y $01$ con $02$, y usa transferencias con signos independientes y amplitud $1/(2M)$ en cada pareja. Cada clase tocada está contenida en una vecindad de masa $\le M$. La independencia de los signos mantiene la media de todos los cruces entre parejas. Así $\beta\le P/4-\sum_{(i,j)}w_i w_j e_{ij}/(4M^2)$. [Coeficientes de orden ocho](moment_rows.json) · [Segunda enumeración](columns_receipt.json)

## Dicotomía, comparación adversaria y alcance

Sea $I$ el indicador de las dos aristas inducidas en cuatro muestras y $Q=\mathbb E I$. Para $\rho>0$, $Q/\rho=2\,\mathbb E_{uv\text{ arista}} E(R)$. En la Región 4 original los extremos pequeño y grande de ese cociente tienen certificados de $\beta\le1/50$. Sirven respectivamente $1/7300,7896/100000$ sin ventana adicional, y $1/4000,7752/100000$ en $1243/5000\le\rho\le3197/10000$. La última fuente da refinamientos de dispersión. Entre esos extremos y para $Q>0$, basta para excluir $\beta\ge b$ que
$$P/4-\mathbb E[I c_{03}]/(4Q)-K(2\kappa\mathbb E[I c]/Q-\kappa^2)< b.$$
La desigualdad elimina simultáneamente toda distribución que viole la fila. Si sólo se necesita $\beta\le b$, basta $\le b$. También cabe escoger por raíz el máximo de los descuentos C086 y del nuevo $G$. Sumarlos exigiría una ley conjunta. $Q=0$ anula la fila de matching. [Extremo pequeño C059](../../nexus_region4/cycle_059/proof.md) · [Cuenta original C060](../../nexus_region4/cycle_060/proof.md) · [Dispersión C086](../../nexus_region4/cycle_086/proof.md)

En la distribución decimal archivada como d_star_n8_tight.json, interpretada como racional decimal y normalizada, el mejor $\kappa$ para la fila de seis sitios es la proyección de $\mathbb E[Ic]/Q$ sobre el intervalo admisible. El óptimo es aproximadamente $0.00437050750$ y su holgura sigue siendo $+0.0000496367152$. En las dos filas de orden ocho, las holguras son $+0.0000500087856$ y $+0.0001011297992$, en las normalizaciones de los ficheros. Queda descartado separar este vector con esta tangente incondicionada al umbral pedido y este tope de grado. La realizabilidad del vector sigue abierta. Los recuentos independientes coincidieron en 67.624 enteros para las tablas cortas y en los cinco coeficientes largos de cada uno de los 410 tipos. [Auditor de seis sitios](verify_six.py) · [Auditor de ocho sitios](verify_columns.py)

Se probaron $C_5$, Petersen, Clebsch, Wagner, Grötzsch, $C_7$ y un grafo construido con las nueve firmas, con pesos uniformes y con pesos desiguales. Se calculó $\beta$ exacta por enumeración de vértices de la caja con suma fija. La transferencia entre dos sitios libres tiene término cuadrático no positivo. Se ensayaron todas las parejas de aristas inducidas sin ordenar en cada grafo. En $C_5$ no hay ninguna. Las pruebas condicionales marcaron únicamente los grafos que satisfacen el tope de grado. Un segundo optimizador por caras y ecuaciones estacionarias contrastó las nueve firmas sobre una raíz de cada realización que tuviera raíces y 728 cuotas en cuatro firmas. [Recibo físico](physical_receipt.json)

Lean 4.21.0 comprobó los lemas de precio y cuotas, la identidad de masa, la ganancia en los extremos, la suma de brazos, el presupuesto, la cota de coordenada, la tangente y la concavidad de intercambio. El recibo registra la huella de fuente y objeto, el tiempo y las dependencias de los teoremas auditados. La vinculación de todos los sumatorios finitos del grafo con los enunciados escalares y la extracción formal de los coeficientes de banderas siguen en papel y Python. El umbral universal solicitado sigue abierto. [Fuente Lean](Structural.lean) · [Recibo Lean](lean_receipt.json)

La descomposición original y el orden de enumeración se atribuyen a Lluis Eriksson, revisión b4e09ef25b7f0998e0ae1c01c39f795f07902fdb. El generador de tipos se importa del verificador MIT preservado en el árbol de fuentes. La reducción de firmas B.4, las leyes B04 y la cuenta C060–C086 proceden del proyecto Erdős128. El paso específico de esta integración es la compra con dos clases del residual marcadas por la segunda arista, sus cotas de seis y ocho sitios, y la cuantificación de su alcance ante los adversarios disponibles. [Trabajo de Eriksson](https://github.com/lluiseriksson/erdos128-matching-intersection/tree/b4e09ef25b7f0998e0ae1c01c39f795f07902fdb) · [Licencia MIT original](../sources/second/LICENSE)


El refuerzo posterior por grados en pares de raíces, sus 1.473 localizadores y las comprobaciones físicas independientes se documentan en [Localizadores de grado](DEGREE.md).
