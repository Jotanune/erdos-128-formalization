# B3 · Guarda uniforme de corte bajo

Sea $G$ un grafo finito simple libre de triángulos, con capacidades reales $w_v\ge0$ de suma uno. Sea $\beta=\min E_G(f)$, donde $0\le f\le w$ y $\sum_v f_v=1/2$, y $E_G(f)=\sum_{\{u,v\}\in E(G)}f_u f_v$. Para un corte que minimiza la energía interior, sean $x\le y=1-x$ las masas de $X,Y$, $j=E_G(w_Y)$ e $i=E_G(w_X)+j$. Si $i\le I=411/10000$, entonces $\beta<T=489/20000$. La prueba usa L04, la completación de un independiente, en el mismo grafo después de borrar las aristas interiores de $X$. [Prueba archivada de L04](../../../.aporithm/research/PAPER_FORMALIZACION_ERDOS128/proof_audit/MAPA_COMPLETO_DE_LA_PRUEBA.md#l04-completación-de-un-independiente-y-función-psi)

## Masas extremas y tres regiones de densidad

Si $x\le1/3$, la mitad proporcional en $Y$ cuesta $j/(4y^2)\le9I/16<T$. Esto incluye $x=0$ y $x=1/3$. Si $x=1/2$, los dos lados son mitades, y su menor coste es a lo sumo $I/2<T$. Ambas compras se admiten con capacidades cero. En lo que sigue $1/3<x<1/2$ y se supone $\beta\ge T$.

La mitad proporcional en $Y$ fuerza $\mu=j/y^2\ge k=4T>0$. Por L04, el borrado de las aristas de $X$ da una mitad de coste a lo sumo $\psi(x)$ en el subgrafo de aristas restantes. Restaurar las aristas borradas añade como máximo $i-j$, ya que $f\le w$. Por tanto $j\le\min(I,I+\psi(x)-T)$. Aquí $\psi_1(x)=3x^2/2-5x/4+9/32$ hasta $3/8$ y $\psi_2(x)=x(1/2-x)/2$ a partir de $3/8$, con ambos valores iguales en la unión.

Tome $M=519/5000$ y $c=37/100$. Para $x\le c$, el margen $M(1-x)^2-I$ es al menos su valor en $c$. Para $c\le x\le3/8$, el margen $M(1-x)^2-I-\psi_1(x)+T$ es cóncavo y queda por encima del menor valor de sus extremos. Para $x\ge3/8$, el margen respecto de $\psi_2$ es una cuadrática convexa, cuyo mínimo en toda la recta da un piso racional. Los cuatro controles son estrictos. Resulta $k\le\mu\le M$. [Comprobación exacta](guard_b03.py)

## Compras en el mismo lado y transición

Normalice $\nu=w_Y/y$, $p=1/(2y)$, $q=1-p>0$, $r=2\mu>0$, y $s=(\mu-kp^2)/q\ge0$. Para $v\in Y$, escriba $d_v=\nu(N_Y(v))$ y $e_v=\sum_{u\in N_Y(v)}\nu_u d_u$. La vecindad es independiente, así que $e_v$ es la energía de todas las aristas que inciden en ella, cada una contada una vez. Por simetría de la adyacencia, $\sum_v\nu_vd_v=2\mu=r$ y $\sum_v\nu_v e_v=\sum_v\nu_v d_v^2$.

- Si $d=d_v\le q$, use $f=y p\nu\mathbf1_{Y\setminus N_Y(v)}/(1-d)$. El denominador cumple $1-d\ge p>0$, el perfil cabe en $w$ y su masa física es $yp=1/2$. Su energía es $y^2p^2(\mu-e_v)/(1-d)^2$, de modo que $e_v\le\mu-k(1-d)^2$.
- Si $d=d_v\ge q$, use $f=y\bigl(\nu-(q/d)\nu\mathbf1_{N_Y(v)}\bigr)$. Ahora $d\ge q>0$, el factor retirado está en $[0,1]$ y la masa vuelve a ser $yp=1/2$. Por independencia de $N_Y(v)$, la energía es $y^2(\mu-(q/d)e_v)$. Por tanto $e_v\le s d$.

Cuando $d=q$, ambos perfiles quitan la vecindad entera y conservan su complemento sin escalar. Las cotas coinciden, pues $\mu-k(1-q)^2=sq$. El caso $d=0$ pertenece a la primera compra. La rama $q=0$ ya se resolvió con $x=1/2$.

## La envolvente contradice el exceso

La esperanza con ley $\nu$ de $e_v-d_v^2+r d_v$ es $r^2$. Completar cuadrados en las dos cotas puntuales da, respectivamente, $A=\mu-k+(k+\mu)^2/(1+k)$ y $B=(s+r)^2/4$. El numerador de $A-r^2$ es $Q(\mu)=-(3+4k)\mu^2+(1+3k)\mu-k$. Se comprueba $Q'(M)>0$ y $Q(M)<0$, de modo que $A-r^2<0$ en todo $[0,M]$. En consecuencia $B\ge r^2$, luego $s\ge r$ por $s,r\ge0$. Multiplicar $s\ge r$ por $y^2q>0$ da $j(1-2q)\ge T$. Como $1-2q=x/y$, resulta $j\ge T y/x$.

La cota de completación $j\le I+\psi(x)-T$ da $T\le x(I+\psi(x))$. En $[1/3,3/8]$, la función $F=x(I+\psi_1(x))$ es convexa porque $F''=9x-5/2>0$, y se comprueban los dos extremos. En $[3/8,1/2]$, para $F=x(I+\psi_2(x))$ se cumple $F''=1/2-3x\le-5/8$. Para $a=2/5$, la cuadrática $F(a)+F'(a)(x-a)-(5/16)(x-a)^2$ domina $F$ en el intervalo. Su máximo en toda la recta es $F(a)+F'(a)^2/(5/4)<T$. El menor margen de esta contradicción y de las dos masas extremas es $T-\max(9I/16,I/2,F(1/3),F(3/8),F(a)+F'(a)^2/(5/4))>0$. La hipótesis de exceso fijó $T$ desde el principio. [Cálculo racional](guard_b03.py)

## Alcance hacia BOUND_STEP_0

El corte admite la dicotomía $i\le411/10000$ o $i>411/10000$ con el mismo umbral $T$, y $1/50\le T<49/2000$. La primera rama es el alcance de la propuesta. Los 123 remanentes se miden en las coordenadas archivadas $(x,\zeta,i,L)$ con la suma de volúmenes de cajas como denominador. El recorte geométrico deja el pinch principal en la rama de corte alto. La cobertura de esa rama y el enlace a la obligación raíz pertenecen a turnos posteriores. [Contrato](contract_strategist.md)

Para la comparación independiente, L09 titula la guarda $i\le1/25$ a $3/125$, pero su demostración fija $I_0=401/10000$. El control de masa exterior sigue estricto con $I_0$, pues $9 I_0/16<3/125$. La guarda B2 usa $I=103/2500>411/10000$ y $T=2449/100000>489/20000$. El expediente V6 citado en la auditoría B2 empieza en $i=39953/940000>411/10000$. La evaluación de dominancia requiere además las demás guardas y pruebas archivadas en el mismo tramo y umbral. [L09](../../../.aporithm/research/VALIDACION_NUCLEO_02450_20261121/PAQUETE_REVISION_PRIVADA_02450.md) · [Guarda B2](../b02/compact_cut_guard.md) · [Auditoría B2](../b02/audit.md)
