# Reconstrucción de la cadena de prueba de beta < 49/2000

Versión 0001, 16 de noviembre de 2026. Constructor: agente `proof_map`, distinto
del integrador y del auditor del bosque. No equivale a revisión humana externa.

Addendum de integración C12: G01 sustituye la invocación espectral por una
identidad finita de Gram auditada, con el mismo factor2. Se conservan las
26fichas originales y se añade una; DAG actual28nodos/69aristas. La versión
previa queda preservada según GRAM_INTEGRATION_v0001 y source_versions.

**Estado actual integrado:** `INTERNALLY_VERIFIED` para49/2000, según
DICTAMEN_ADVERSARIAL y FULL_FRACTION_RECEIPT_20261117. Las implicaciones
analíticas se reconstruyen con el ámbito indicado; BCL es entrada externa.
La nueva ejecución de todas las hojas y su recepción distinta ya terminaron.
El dictamen inicial condicional se conserva en las versiones históricas.
No se certifican revisión humana, novedad mundial ni1/50. Lean sigue parcial,
con alcance por nodo en LEAN_DEPENDENCY_CROSSWALK y auditorías hasta§19.

El nombre de este archivo designa el mapa de toda la cadena, no una declaración
de formalización o de aceptación incondicional del teorema por esta sesión.

## 1. Enunciado, objetos y fuentes exactas

Para todo grafo finito simple sin triángulos G=(V,E), y todo w:V→R con w_v>0 y
Σw_v=1, existe f con 0≤f_v≤w_v, Σf_v=1/2 y

\[
 E_G(f)=\sum_{\{u,v\}\in E}f_uf_v< T=49/2000.
\]

Cada arista se cuenta una vez. Se prueba por contradicción suponiendo que TODAS
las mitades cuestan al menos T. No se cambia el grafo o los pesos en los momentos
ni se imponen regularidad, GLOBAL-FIRST, R3, R4, BAND o LOW-BASE.

Fuentes leídas por este constructor, todas de sólo lectura:

| Alias | Localizador desde la raíz del proyecto | Uso |
|---|---|---|
| F69 | `Investigacion_Posterior/COTA_UNIVERSAL_Y_PRECIOS.tex`, §§69–71 | Reducciones físicas y rama de corte barato |
| F2 | `.aporithm/research/COTA_GLOBAL_0249/COTA_POR_DOS_REFERENCIAS.md` | Identidad del corte, vecindad, espectro uniforme |
| FW | mismo directorio, `COTA_GLOBAL_PONDERADA.md` | Referencia por grado y conversión física |
| FM | mismo directorio, `COTA_POR_EL_MINIMO_COMUN.md` | Mínimo residual común y extensión final |
| FJ | mismo directorio, `PRECIO_Y_GRADO_CONJUNTOS.md` | Momentos, duales, modos de intervalo |
| FB | mismo directorio, `CERTIFICADO_024889/PRUEBA_RESPALDO.md` | Transferencia de BCL e interpolación |
| FC | `proof_audit/source_extracts/CD1_PROOF_AND_HANDOFF.v0001.md`, §8 | Completación por independencia |
| P0 | `Checkpoint1/CHECKPOINT1_ERDOS128.tex`, sección «Una cota que vale para todo el grafo finito» | Corroboración de antecedentes y normalización |
| C0 | `verificar_minimo_comun.py` | Todas las ramas analíticas heredadas |
| C1 | `refinar_coste_y_cruce.py` | Refinamiento interior completo |
| C2 | `momentos_conjuntos.py` | Momentos directos y consumidor |
| C3 | `duales_polinomicos.py` | Supremos continuos/Bernstein |
| C4 | `intervalos_centrados.py` | Encierro centrado y Bernstein rápido |
| C5 | `verificar_momentos_conjuntos.py` | Lector global, dos raíces |
| C6 | `CERTIFICADO_024889/momentos_de_precio_y_cuota.py`, clase Interval | Aritmética racional de intervalos |

Los módulos C0–C6 están en `.aporithm/research/COTA_GLOBAL_0249/`. FC se extrajo
sin cambiar bytes del miembro `chatgpt_CD1_H8_20261025/CD1_PROOF_AND_HANDOFF.md`
de `Checkpoint1/01_INVENTARIO/copias/lote-0030.zip`. Su SHA-256 es
`b1c20562d7e5634dd93acca41e9a5672a4f89b4042ed9489a0dfcbad70310e0a`.
El manifiesto adjunto identifica también el contenedor. La presentación de
caracteres defectuosos del original no se ha corregido alterando la fuente.

No se leyeron ni reprodujeron matrices de banderas externas de BCL. Tampoco
se reauditaron pruebas regionales R3 o la investigación 0,02445. Las adiciones
posteriores «Mantener el segundo momento del desequilibrio» de FJ, la reparación
cúbica, el contraste H y los consumidores de 0,02445 **no** son dependencias
de la cobertura aceptada 0,02450.

En la fuente primaria BCL consultada por el integrador, el resultado se numera
Theorem 1.2(a,b); fuentes internas dicen 2(a,b). Debe citarse con versión, no
inventar una numeración uniforme. La dependencia es la publicación de
EuroComb/resumen extendido, no una auditoría propia de sus certificados.

## 2. Grafo de dependencias y estados

El archivo `DEPENDENCY_GRAPH.json` contiene nodos y aristas. Lectura resumida:

```mermaid
graph TD
  DEF[Definiciones físicas y compacidad] --> PURE[Compras puras]
  MANTEL[Mantel ponderado] --> COMP[Completación psi]
  BCL[BCL externo 1.2 a,b] --> CUT[Transferencia y corte óptimo]
  COMP --> REG[Rama i menor o igual a 1/25]
  PURE --> REG
  REG --> ROOT[Dominio de dos raíces]
  CUT --> ROOT
  COMP --> ROOT
  ROOT --> PRICE[Precios y dominio de sitios]
  PURE --> MOM[M1 M2 M3]
  PRICE --> MOM
  MOM --> DUAL[Duales continuos]
  MOM --> DIRECT[Momentos directos]
  PRICE --> LEGACY[Desigualdades heredadas]
  ROOT --> REF[Corte con dos referencias]
  REF --> SPEC[Estimación espectral por grado]
  GRAM[Identidad finita de Gram G01] --> SPEC
  REF --> MIN[Mínimo residual común]
  SPEC --> CONSUMER[Consumidor físico]
  MIN --> CONSUMER
  DUAL --> CONSUMER
  DIRECT --> CONSUMER
  CONV[Dos mitades de cada corte] --> CONSUMER
  DUAL --> BERN[Bernstein e intervalos centrados]
  BERN --> FOREST[Bosque racional completo]
  CONSUMER --> FOREST
  LEGACY --> FOREST
  FOREST --> MAIN[Contradicción beta mayor o igual a 49/2000]
```

Para los lemas elementales y reconstruidos se usa `PROVED_WITH_SCOPE` en el
sentido matemático de APORITHM, no «formalizado en Lean». Auditoría externa:
`NOT_REVIEWED`. BCL es `EXTERNAL_THEOREM`. La cobertura es una entrada
computacional cuya recepción efectiva debe enlazarse al informe del auditor.
Cada ficha siguiente explicita enunciado, dependencias, prueba y fronteras;
la indicación Lean original clasifica factibilidad, no una compilación que no
se ejecutó al construir el mapa. El alcance compilado posterior, nodo a nodo,
está en [LEAN_DEPENDENCY_CROSSWALK.md](LEAN_DEPENDENCY_CROSSWALK.md), ligado al
sello y auditoría indicados allí. Un sublema formal no acredita todo el nodo.

## 3. Lemas de fundamento y transferencias

### L01. Existencia del mínimo y tratamiento del soporte

**Enunciado.** El conjunto Q(w)={f:0≤f≤w, Σf=1/2} es no vacío y compacto.
E_G alcanza su mínimo beta. Eliminar vértices de capacidad cero conserva Q,
energía y beta; por tanto el teorema para pesos positivos implica el mismo
enunciado para pesos no negativos de masa uno.

**Prueba.** w/2 es factible; Q es cerrado y acotado en dimensión finita y E es
un polinomio continuo. Si w_v=0, necesariamente f_v=0. No hay un grafo de
soporte vacío porque la suma de pesos es uno.

**Fronteras/Lean.** La estrictitud del teorema no proviene de pasar al límite.
Compacidad en dimensión finita es directamente formalizable con Mathlib.
Estado: `PROVED_WITH_SCOPE`, sin referencia externa.

### L02. Redondeo de perfiles y transferencia al problema finito

**Enunciado.** Hay un mínimo físico con a lo sumo una coordenada estrictamente
entre 0 y w_v. Para pesos 1/n, si n es par hay un mínimo integral; si n es
impar, retirar su única coordenada 1/(2n) deja floor(n/2) vértices con energía
no mayor. La cota física estricta T implica menos de T n² aristas.

**Prueba.** Dados dos parciales u,v, mover masa t de v a u en todo el intervalo
factible conserva la cuota. La energía es afín si uv no es arista y tiene
término cuadrático −t² si lo es. El mínimo de esa función cóncava se alcanza
en un extremo, que satura al menos una coordenada. Iterar finitamente.
Con capacidades uniformes la cuota determina la coordenada que queda.

La transferencia inversa de una cota no estricta clásica a pesos racionales
usa blow-ups de orden par; proyectar una selección conserva energía. Para
pesos reales, tomar un subsucesión convergente de perfiles factibles de
aproximantes. Esta última operación conserva ≤, no necesariamente <. La prueba
actual aplica sus desigualdades directamente a reales y obtiene < por
contradicción, evitando ese problema.

**Control.** C5 uniforme tiene beta=1/50 y el problema clásico de orden cinco
admite dos vértices independientes. No deben identificarse sus valores a orden
impar. Lean: elemental, pero inducción del redondeo exige trabajo adicional.

### L03. Mantel ponderado

**Enunciado.** Para todo subgrafo TF y masas z_v≥0 de suma m, E(z)≤m²/4.

**Prueba independiente.** Al maximizar E sobre el simplex compacto, escoger un
mínimo soporte entre los máximos. Si dos vértices positivos son no adyacentes,
la transferencia entre ellos es afín y un extremo no disminuye E, reduciendo
soporte. Así el soporte es una clique de tamaño a lo sumo dos. El producto de
sus masas es ≤m²/4. Para m=0 la energía es cero.

**Uso/Lean.** Sólo se necesita en L04; no requiere BCL ni Razborov. Formalizable
por argumento finito o por un teorema de Mathlib con puente explícito.

**Actualización C11:** WeightedMantel.lean demuestra directamente el enunciado
homogéneo con pesos reales no negativos, incluido m=0, mediante presupuesto
de grados y varianza. Clean/build y auditoría de enunciados92/58 PASS;
addendum14 VALID_WITH_SCOPE. No depende de aceptar Mantel como premisa ni
del argumento de máximo soporte anterior. Es sólo L03, no la completación.

### L04. Completación de un independiente y función psi

**Enunciado.** Si existe un independiente de masa al menos a≥1/3, entonces
beta≤psi(a) para 1/3≤a≤1/2, y beta=0 si a≥1/2, donde

\[
\psi(a)=\begin{cases}
3a^2/2-5a/4+9/32,&1/3\le a\le3/8,\\
a(1/2-a)/2,&3/8\le a\le1/2.
\end{cases}
\]

**Prueba reconstruida de FC §8.** Sea A un independiente de masa máxima alpha.
Si alpha≥1/2, seleccionar una porción de masa 1/2. Si 1/3≤alpha<1/2, poner
k0=1/2−alpha>0. Empezar con B=A y añadir masa exterior de grado hacia B a lo
sumo k0, hasta completar la mitad o no poder continuar. Cada operación agota
un tipo o termina. Se permite dividir un vértice en gemelos independientes;
esto conserva exactamente energía e independencia ponderada. Si se completa,
el coste es ≤k0²≤alpha k0/2.

En la parada b=w(B)<1/2 y E(B)≤k0(b−alpha). Todo tipo restante tiene grado
hacia B estrictamente mayor que k0. Los restantes de grado >b/2 forman un
independiente C: las vecindades de dos extremos de una arista son disjuntas.
Como w(C)≤alpha, se puede escoger D fuera de B∪C con masa
d0=1−alpha−b. Para z∈D, k0<s_z=w(N(z)∩B)≤b/2. Poner h0=1/2−b.

Si algún v∈B tiene al menos h0 vecinos en D, seleccionar h0 de esa vecindad
independiente. Cuesta a lo sumo

\[
 H=k_0(b-\alpha)+(b/2)h_0
 =3\alpha^2/2-5\alpha/4+9/32-(b-3/4+\alpha)^2/2.
\]

Para alpha≤3/8 esto es ≤psi(alpha). Para alpha≥3/8 el vértice de la parábola
está a la izquierda de b≥alpha y el máximo es H(alpha)=alpha k0/2.

En otro caso, para v∈B sea r_v=w(N(v)∩D)<h0. Tomar E=N(v)∩D completo y la
fracción theta=(h0−r_v)/(d0−r_v) del resto F=D\E. Se cumple
d0−r_v≥d0−h0=k0>0 y 0≤theta≤1. E es independiente, E(E,F)≤r_v(d0−r_v)
y L03 da E(F)≤(d0−r_v)²/4. El coste de la mitad es a lo sumo

\[
k_0(b-\alpha)+E(B,E)+(b/2)(h_0-r_v)
+r_v(h_0-r_v)+(h_0-r_v)^2/4.
\]

Promediar v con pesos w_v/b, legítimo porque b≥alpha>0. Entonces
rho_bar=E r_v=(1/b)∫_D s_z dw_z≤d0/2. Además
E E(B,E)=(1/b)∫_D s_z²dw_z≤(k0+b/2)rho_bar−k0 d0/2,
por (s_z−k0)(s_z−b/2)≤0. Tras Jensen sobre el cuadrado negativo, la cota
es una parábola cóncava en rho_bar cuya derivada en d0/2 es (b−alpha)/4≥0.
Su máximo en [0,d0/2] vale

\[
\alpha k_0/2+(1-3\alpha)(b-\alpha)/2-3(b-\alpha)^2/16
\le\alpha k_0/2.
\]

Para alpha≤3/8, psi(alpha)−alpha k0/2=2(alpha−3/8)²≥0. Ambas ramas de psi
son decrecientes y coinciden en 3/8. Puesto que alpha≥a, beta≤psi(alpha)≤psi(a).

**Auditoría/atribución.** Lema reconstruido, no un resultado nuevo atribuido a
esta misión; el antecedente es el argumento de completación de Razborov y
las notas citadas. Su prueba anterior permite prescindir de asumir ese teorema
externo como caja negra. La búsqueda bibliográfica del integrador debe fijar
la atribución exacta. Lean: pendiente, construcciones finitas no triviales.

### L05. BCL y su transferencia ponderada

**Entrada externa exacta necesaria.** Para grafos TF ordinarios de orden n
suficientemente grande, existe un corte con coste interno ≤n²/23,5; si además
e(G)≥(3197/10000) binom(n,2), existe uno con coste ≤n²/25. Se usa la versión
primaria de BCL identificada arriba, no los verificadores históricos como prueba
de BCL.

**Consecuencia ponderada.** Para el coste mínimo i de bipartización,
i≤I=2/47; si rho=2E(w)>R=3197/10000, entonces i≤1/25.

**Prueba.** Para w_v=k_v/N racional, sustituir v por k_v gemelos independientes
de masa 1/N. Multiplicar simultáneamente multiplicidades permite N arbitrariamente
grande, cubriendo «n suficientemente grande». El coste interno de un corte
que envía masa z_v de cada tipo a la izquierda es
Σ_edges[z_u z_v+(w_u−z_u)(w_v−z_v)]. Es afín en cada z_v cuando las demás
coordenadas están fijas. Redondear un tipo a 0 o w_v sin aumentar el coste,
y repetir, produce un corte de originales. La densidad binomial del blow-up
es rho N/(N−1), mayor que R cuando rho>R. Para pesos reales aproximar por
racionales conservando esa condición abierta. El mínimo de los 2^|V| costes
polinómicos es continuo, así se conserva ≤.

**Fronteras.** Sólo se necesita la implicación para rho>R; su contraposición
i>1/25 ⇒rho≤R es exacta. No se necesita demostrar BCL en rho=R por una
perturbación adicional. El grafo vacío tiene i=0. Lean: transferencia pendiente;
BCL debe marcarse como dependencia externa, nunca como axioma que afirma beta.

### L06. Interpolación opcional del techo de energía

**Enunciado.** Si 0<t<1 e i>1/[25(1−t)²], entonces

\[
 E(w)\le\frac{R-t^2/2}{2(1-t^2)}
 -\frac{t}{1+t}\frac{\operatorname{Var}_w D}{\rho},
\quad D_v=w(N(v)),\quad\rho=2E(w)>0.
\]

**Prueba.** Para cada arista ab, w_t=(1−t)w+t(delta_a+delta_b)/2. Todos los
productos adicionales de pesos son no negativos, de modo que cada corte
cuesta al menos (1−t)²i>1/25. L05 implica rho(w_t)≤R. Exactamente,
rho(w_t)=(1−t)²rho+t(1−t)(D_a+D_b)+t²/2. Elegir la arista orientada ab
con probabilidad w_a w_b/rho: la media de D_a+D_b es 2E_w D²/rho.
Despejar y usar E_w D=rho prueba la fórmula. La hipótesis i>0 garantiza aristas
y rho>0. En C0, t=1/42 y el término de varianza se descarta; sólo se rebaja
un techo de E(w), nunca se transfieren mitades de w_t al original.

## 4. Reducción al dominio certificado

### L07. Corte óptimo y datos locales

Fijar un corte X,Y que minimice el coste interno i, con masas x≤y=1−x,
a=E(X), j=E(Y), i=a+j. Su coste cruzado es xyL. Cuando x,y>0 definir
nu=w|Y/y, pi=w|X/x, p=1/(2y), q=1−p, h=x/y, mu=j/y², r=2mu, k=4T.
El grado d en Y se mide con nu y e_v=∫_{N_Y(v)}d dnu. Entonces
E_nu d=r y E_nu e=E_nu d² por Fubini.

Mover un vértice entre los lados no disminuye i; para v∈Y, d_v≤c0_v,
c0_v=w(N_X(v))/y. Para b∈X, d_X(b)≤w(N_Y(b)). TF da
c0_u+c0_v≤h en cada arista uv de Y. No se requiere unicidad del corte.

L04 bajo beta≥T>3/128 implica alpha<3/8. En las hojas nuevas mejora a
A=3673/10000 porque psi(A)−T=−2213/200000000<0. Así

\[
0\le d\le A/(2y),\qquad
d/h\le W=c^0/h\le\min(1,(A/y-d)/h),\qquad E_\nu W=L.
\]

La vecindad completa es independiente, de masa y(d+c0)≤alpha<A.
El paso a ≤A amplía el dominio y es válido para certificarlo.

### L08. Dos compras puras y el momento básico

Todo perfil de fracciones g en Y con masa relativa p produce una mitad del
original de energía ≥T. En particular mu≥k y j≥4Ty². Para d≤q tomar
p/(1−d) del complemento de la vecindad independiente; su energía local es
(p/(1−d))²(mu−e). Para d≥q retirar q/d de la vecindad independiente del
perfil lleno; su energía es mu−q e/d. Por tanto

\[
e\le\begin{cases}\mu-k(1-d)^2,&d\le q,\\ sd,&d\ge q,\end{cases}
\quad s=(\mu-kp^2)/q.
\]

Las divisiones son lícitas cuando q>0. En la primera rama 1−d≥p>0; en la
segunda d≥q>0. En d=q las fórmulas coinciden. Integrar e−d²+rd da r²;
los máximos de las dos parábolas en toda la recta son
A1=mu−k+(k+mu)²/(1+k), A2=(s+r)²/4. Si A1<r², entonces A2≥r².
Como s≥0, se deduce s≥r, equivalente a jh≥T.

**Advertencia esencial.** En el dominio de 02450 NO se impone jh≥T sin
esta guarda. sigma=s−r y delta=h/2−t pueden ser negativas.

### L09. Rama i≤1/25: beta≤3/125

**Dependencias.** L04, L07, L08; no requiere el certificado 0249 ni sus hojas
de momentos. Se reproduce aquí el puente que usa la cobertura actual.

Tomar b0=3/125 e I0=401/10000. Supuesto beta≥b0 e i≤I0, para
x∈[1/3,1/2] se tiene 4b0≤mu≤min(I0,I0+psi(x)−b0)/(1−x)².
La derivada en mu de M(mu,k)=mu−k+(k+mu)²/(1+k)−4mu² es
1+2(k+mu)/(1+k)−8mu; la derivada en k es −(1−mu)²/(1+k)²≤0.
512 intervalos racionales prueban M<0 y la monotonía en mu hasta el techo
correspondiente para k=4b0. Para b=beta≥b0, el techo de mu sólo disminuye
y M no aumenta con k. L08 fuerza jh≥beta.

Borrar sólo las aristas de X permite aplicar L04 y restaurar a=i−j; así
beta≤i−j+psi(x). Combinar con jh≥beta da
beta≤x(i+psi(x)). Si i≤1/25, la rama x∈[1/3,3/8] es convexa y sus dos
extremos son <3/125; en [3/8,1/2],

\[
3/125-x(1/25+\psi(x))=(x-2/5)^2(x/2+3/20)\ge0.
\]

Los extremos x≤1/3 y x=1/2 se tratan con perfiles proporcionales o los dos
lados completos, y dan cotas aún menores. Resulta beta≤3/125. En particular,
bajo beta≥49/2000>3/125 necesariamente i>1/25; por L05, E(w)≤R/2.

**Evidencia nueva.** `verificar_reduccion_regional.py`, biblioteca estándar,
no importa C0–C6. Comando desde la raíz:

```powershell
python -B .aporithm/research/PAPER_FORMALIZACION_ERDOS128/proof_audit/verificar_reduccion_regional.py --output .aporithm/research/PAPER_FORMALIZACION_ERDOS128/proof_audit/REGIONAL_REDUCTION_v0001.json
```

Resultado: PASS, 512 intervalos, mayor margen
−105997705406728727/567470501430800000000, menor derivada
76559843711/139412570000>0. También compara exactamente los coeficientes de
la identidad cúbica. El chequeo escalar no sustituye la demostración de L08.
El valor máximo con i=1/25 puede alcanzar 3/125 en x=2/5; no debe declararse
una desigualdad estricta en esta rama.

**Simplificación independiente revisada durante esta misión.** El auditor
`independent_audit` obtuvo un techo uniforme mu≤M=203/2000, sin 512
subintervalos. Es suficiente partir en c=371/1000:

- Para x≤c, mu≤I0/(1−c)²<M.
- En [c,3/8], Q1(x)=M(1−x)²−(I0−b0+psi1(x)) es cóncava; sus
  valores extremos son 192123/2000000000 y 71/640000, ambos positivos.
- En [3/8,1/2], Q2(x)=M(1−x)²−(I0−b0+psi2(x)) es convexa;
  su mínimo es 439/4010000>0, obtenido en su vértice racional interior.

Para k0=12/125, el numerador de la derivada de M(mu,k0) en mu es
al menos 75131/125000>0 y M(M,k0)=−65407/548000000<0. La derivada
respecto de k sigue siendo −(1−mu)²/(1+k)². Esto sustituye la partición
de 512 intervalos por dos parábolas y comprobaciones de signo exactas.
Se han leído el programa `reproducibility/independent_boundary_guards.py`
y sus fórmulas y se ha ejecutado de nuevo satisfactoriamente. Su nombre de
campo `pure_guard_mu_derivative_lower` representa el **numerador** de la
derivada, cuyo denominador positivo es 1+k0; no confundir ambos valores.
El verificador de 512 intervalos se conserva como contraste de implementación.
La atribución de esta simplificación al auditor evita presentarla como un
resultado histórico recibido o una nueva cota universal.

### L10. Dos raíces y coordenada de energía

La mitad proporcional en Y cuesta j/(4y²)≤I/(4y²). Si x≤1/3 esto es
≤9I/16=T−53/94000<T. Si x=y=1/2, uno de los lados cuesta ≤i/2≤I/2<T.
Para x≥1/3, L04 restaurado da j≤min(I,I+psi(x)−T), mientras L08 da
j≥4Ty². En [23/50,1/2],
F(x)=4T(1−x)²+T−I−psi(x) es positivo: en 23/50 vale
38881/29375000, su derivada vale 651/6250 y su segunda derivada 8T+1>0.
Así ese intervalo es imposible.

Queda 1/3<x<23/50, 1/25<i≤2/47, 0≤L≤1 y

\[
j=(1-\zeta)4Ty^2+\zeta\min(I,I+\psi(x)-T),\qquad 0\le\zeta\le1.
\]

Si los extremos coinciden, cualquier zeta representa ese j. Si el superior es
menor que el inferior, la caja es imposible. Las dos raíces C5 son
[1/3,3/8]×[0,1]×[1/25,2/47]×[0,1] y
[3/8,23/50]×[0,1]×[1/25,2/47]×[0,1]. Incluyen todas las fronteras;
la coincidencia en x=3/8 es una superposición válida y psi es continua allí.

## 5. Compras con precio y momentos

### L11. Campo reducido heredado y precio físico exacto

**Parte heredada.** Si i≤I' y E(w)≤P con P≥3I', hay un campo d≤c≤c0
con E c≤C0=(P−I')/y² y reducción total E(c0−c)≤(I'−i)/y². Si hace falta,
reducir proporcionalmente c0−d hasta la media C0. Es posible porque
E d=2j/y²≤2I'/y²≤C0. Si C0=E d se toma c=d; no dividir por cero.
Llenar X y añadir en Y una compra g de cuota q da, después de esa pérdida,
E_nu(g)+E(cg)≥tq, t=(T−I'+j)/(y²q).

El techo opcional P=min(P_global,max(3I',I'+xy L_+)) conserva E c0≤(P−i)/y²
y la posibilidad de reducción. C0–C1 sólo usan esa desigualdad, no una
identidad falsa entre su media y el cruce físico.

**Parte nueva.** Para c0 no se reduce nada: E c0=hL y
E_nu(g)+E(c0g)≥tq con t=(T−i+j)/(y²q). Se puede sustituir i por el extremo
i_+ de una caja SOLO en esta garantía inferior de precio, dando t_under≤t.
El coste i original conserva todo su intervalo en el consumidor.

### L12. Compra de vecindad y cota puntual de precio

Poner Z_v=∫_{N_Y(v)}c dnu. Si d≥q, la compra q/d en la vecindad es
independiente y da Z≥td. Si d≤q, tomar toda la vecindad y theta=(q−d)/(1−d)
del complemento; el coste exacto es
theta²mu+theta(1−theta)e+(1−theta)Z+theta E c.
Insertar L08 y el techo E c≤C0 para despejar

\[
Z\ge td-C(q-d)_++k(q-d)_+^2,\quad
C=(C_0+\mu-t-kp^2)/p.
\]

Se usa 1−theta=p/(1−d)>0. En la parte nueva C0=hL es exacto. Por TF,
Z≤d(h−c0_v), incluso para el campo reducido, porque c≤c0 en sus vecinos.
Para d>0 esto da (D),
W≤[h−t+(Cw−kw²)/d]/h, w=(q−d)_+.
En d=0 NO se divide: se usan sólo los otros límites del dominio.

### L13. Tres momentos físicos

Con V=d−r, sigma=s−r, H(d)=(s−2kp)w−kw² y U={W>1/2},

\[
 r\sigma+E[H-V^2]\ge0\quad(M1),\qquad
 \mu-E[d1_U]\ge0\quad(M2),
\]
\[
 E[hdW-td+Cw-kw^2]\ge0\quad(M3).
\]

M1 es la integral de L08 escrita como e≤sd+H y E e=E d².
M2 usa que U es independiente: dos extremos internos de una arista cumplen
W_u+W_v≤1. Integrar d sobre U cuenta sólo una vez cada arista incidente,
y por ello no supera mu. M3 integra L12 y usa E Z=E(dc0)=E(hdW).
Además E V=0 y E(W−L)=0. No hay ninguna hipótesis de independencia
probabilística entre d y W. Todos pertenecen al mismo original/corte.

### L14. Duales de los dos observables

Para B,K,N≥0 y a,e0 reales, sea
D=aV+e0(W−L)−BV²+BH−Kd1_U+N(hdW−td+Cw−kw²).
L13 implica E D+Br sigma+Kmu≥0. Con
J_b=E_nu(Y\N_Y(b)), Jbar=E_pi J_b=mu−E(dW), resulta

\[
\bar J\le r(1/2-L)+Br\sigma+K\mu+\sup[D-V(W-L)],
\]
\[
rB_w\le Br\sigma+K\mu+\sup[D+d|2W-1|],
\quad B_w=E_{\nu_d}|2W-1|.
\]

La identidad Jbar=r(1/2−L)−E[V(W−L)] prueba la primera. La segunda
usa rB_w=E d|2W−1|. Se puede elegir un dual diferente para cada observable:
ambas conclusiones valen simultáneamente para la misma ley de sitios. r>0
porque j≥4Ty²>0. Un supuesto techo negativo de Jbar o de B_w contradice
su no negatividad; no se usa para fabricar una estimación espectral.

### L15. Evaluación directa que retiene los cuadrados

Para n=E(q−d)_+, Cauchy da Var(d)≥4n(n+r−q), pues
E|d−q|=2n+r−q. M1 y E w²≥n² dan

\[
(4+k)n^2+[4(r-q)-(s-2kp)]n\le r\sigma.
\]

Se intersecta n≥(q−r)_+, n≤q, y, cuando dmax≥q,
n≤q(1−r/dmax). La última sale de (q−d)_+≤q(1−d/dmax) para 0≤d≤dmax.
Si el mínimo de la parábola en el intervalo supera el techo r sigma, no
hay distribución. En otro caso, bisecar sólo a partir del vértice en la rama
creciente conserva un extremo superior válido. M3 da
Jbar≤[r(h/2−t)+Cn−kn²]/h, cuyo máximo en el intervalo incluye el vértice
C/(2k). La cota de sesgo B_w≤[4(mu delta_++C_+n)/h+2J]/r proviene
del precio en U y de E_{nu_d}(2W−1)=−2Jbar/r. Se puede debilitar Jbar a J
en ese término positivo. C2 implementa estas consecuencias, sin nuevos supuestos.

## 6. Corte aleatorio, espectro y mínimo residual

### L16. Identidad del corte con dos referencias

S_bv=2·1_{bv∈E}−1, m_b=E_nu S_bv, h_v=E_pi S_bv=2W_v−1,
K_uv=E_pi S_bu S_bv. K es semidefinida positiva por ser matriz de Gram.
Elegir b∼pi y u∼nu independientes, o b∼pi y u∼nu_d independientes,
dnu_d=(d/r)dnu. Dar a v∈Y signo S_bv y a e∈X signo −S_bu S_eu.
Para CADA realización es un corte del original. No se condiciona b en u.

En Y la energía monocromática es y²J_b. En X, con u uniforme, es a−G_X,
G_X=Σ_b w_b d_X(b)s_b, s_b=nu(N_Y(b)); con u∼nu_d es B_X/r,
B_X=Σ_b w_b d_X(b)J_b. Esto usa disjunción de las vecindades de una
arista de X, y la identidad r=2mu, no independencia entre sus incidencias.

El coste esperado cruzado es exactamente

\[
xyL/2-xy\{E_{u,v}K_{uv}^2+E_{b,u}[m_bS_{bu}h_u]\}/4,
\]

donde u lleva la ley elegida y v∼nu. Se verifica expandiendo
1_{ev∈E}=(1+S_ev)/2 y la indicadora de monocromía. Su segundo término
de correlación tiene módulo ≤M B, si M≥E_pi|m_b| y B≥E_u|h_u|,
porque las referencias b,u se escogieron independientemente. La cota deja
explícita exactamente dónde interviene esa independencia.

### L17. Estimación espectral uniforme

Elegir una raíz b con J_b≤J, donde J≥Jbar. El bloque B_Y de aristas
entre S_b y su complemento es bipartito y tiene masa orientada r_B≥r−2J.
En una arista uv, K_uv=−1+2p_uv, siendo p_uv la probabilidad de que una
referencia de X no toque a ninguno. ∫A_uv p_uv dnu²=2Jbar≤2J; así
−Tr(B_Y K)≥r_B−4J. La parte espectral negativa de B_Y tiene norma de
Hilbert–Schmidt al cuadrado r_B/2, por simetría del espectro bipartito.
Como K≥0, Cauchy–Schwarz da
Tr K²≥2(r_B−4J)²/r_B. Si r>6J, la función (v−4J)²/v crece para
v≥r−2J>4J, y resulta Tr K²≥2(r−6J)²/(r−2J).

El argumento es para operadores en el espacio con pesos nu; usar matrices
ordinarias sin insertar sqrt(nu) alteraría las trazas. Si la guarda falla,
no se aplica. Lean: teoría espectral finita pendiente.

### L18. Estimación espectral por grado, con aislados

Tomar una raíz que minimice J_b y poner m=min_b J_b. Usar
D=diag(d/r), K'=D^(1/4)KD^(1/4), B'=D^(−1/4)B_Y D^(−1/4).
En d=0 la inversa se define cero; la fila correspondiente de B_Y es cero,
y Tr(B'K')=Tr(B_YK). K' es positiva y B' sigue siendo bipartita.

AM–GM da ||K'||²≤E_{nu_d×nu}K². Asimismo,

\[
||B'||^2=r\int B_{uv}/\sqrt{d_ud_v}\,d\nu^2
\le r\int B_{uv}/d_u\,d\nu^2
\le r(1-2m/d_{\max}).
\]

La última usa ∫A_uv/d_u dnu²=nu({d>0})≤1 y
∫(A−B)_uv/d_u dnu²≥2m/dmax. Las divisiones se restringen a d_u,d_v>0.
También −Tr(B_YK)≥r−2m−4J. Bajo r>6J y dmax>2J≥2m,

\[
\mathcal P=E_{\nu_d\times\nu}K^2\ge
\frac{2(r-2m-4J)^2}{r(1-2m/d_{\max})}.
\]

El numerador interior es positivo ANTES de elevar al cuadrado. Son esenciales
la misma raíz m y el signo estricto del denominador. La versión sin m usa
2(r−6J)²/r; una versión mejorada sustituye m por J sólo después de verificar
monotonía en [0,J] y 2dmax≥r.

### L19. El mismo m controla el coste dentro de X

Como d_X(b)≤alpha/2≤A/2,
B_X=Σ w_b d_X(b)[m+(J_b−m)]≤2am+(Ax/2)(Jbar−m).
Se puede sustituir Jbar por J. El coeficiente 2a−Ax/2≤0 porque
2a=Σw_b d_X(b)≤Ax/2. Al evaluar con extremos exteriores se usa
(Ax/2)J+min(0,2a_upper−Ax/2)m0 para m∈[m0,m1], con Ax/2
reemplazado por un techo compatible de toda la caja. No se elige una raíz
para el espectro y otra para este término: el mínimo es común.

### L20. Sesgos de raíces y refinamiento por m

E_pi m_b=2L−1. Las compras puras retirando cuota q del complemento de S_b
son factibles porque ys_b≤alpha<A<1/2, luego 1−s_b>q. Evaluar el perfil
lleno con esa retirada da

\[
s m_b\le\sigma-2(1-q/(1-s_b))J_b.
\]

En particular m_b≤sigma/s cuando s>0. Además
s(1−s_b)≥mu+(1−q/(1−s_b))J_b≥mu,
de modo que 1−s_b≥max(1−A/y,r/(2s)). Para una pieza m≥m0, si ese
extremo inferior v0>q, se obtiene
mtop=[sigma−2(1−q/v0)m0]/s. En intervalos el denominador se escoge según
el signo del numerador. Si 2L−1>mtop, la pieza es imposible; en otro caso
M≤1−2L+2(mtop)_+ porque E|m|=−E m+2E m_+.

Sin este refinamiento sigue M≤min(1,1−2L+2sigma_+/s). Un extremo negativo
de esa cota no se puede usar sin la interpretación de imposibilidad o la
ampliación a max(0,·). Las hojas nuevas exigen s>0; con guardas fallidas no
declaran éxito. Otras cotas válidas son M≤(2J+sqrt(Var d))/r, deducida de
rm_b=−2J_b−∫S_bv(d−r)dnu, y las cotas proporcionales de L22.

### L21. Conversión de cada corte en dos mitades físicas

Un corte arbitrario tiene masas (1+omega)/2 y (1−omega)/2, energías
internas a1,a2, cruce c*, y omega∈[0,1]. Tomar lambda=1/(1+omega).
La primera mitad ocupa lambda del lado grande; la segunda llena el pequeño
y ocupa 1−lambda del grande. Cada una tiene masa EXACTAMENTE 1/2 y respeta
capacidades. Sus energías son lambda²a1 y a2+(1−lambda)c*+(1−lambda)²a1.
Con probabilidades 1−lambda/2 y lambda/2, la energía media es

\[
\frac{i_*+\omega E(w)}{2(1+\omega)^2},\qquad i_*=a_1+a_2.
\]

Si beta≥T, para cada corte i_*≥2T+(4T−E(w))omega+2T omega².
Promediar y usar Jensen E omega²≥(E omega)² da
2T≤E i_*+(E(w)−4T)z−2Tz², z=E omega.
En la ley L16, omega=|ym_b−xS_bu h_u|, por lo que z≤yM+xB.
Con E(w)≤P se maximiza la parábola sobre 0≤z≤min(1,yM+xB).
Puede usarse (P−4T)_+ y su vértice truncado; esto sólo amplía la cota.

Casos frontera omega=0 y omega=1 están incluidos, sin división por cero.
El corte equilibrado da beta≤i_*/2. Lean: construcción física/algebraica
prioritaria y directamente formalizable.

### L22. Ramas heredadas del lector: obligaciones completas

Además de L15 y los duales, el certificado puede usar C0. Su función `sign`
no acredita un resultado sólo por devolver un texto: las siguientes
implicaciones justifican todas sus rutas de éxito.

| Resultado de C0 | Desigualdad/razón de contradicción |
|---|---|
| `energia_del_lado` | El intervalo j≥4Ty² y j≤min(I,I+psi(x)−T) es vacío |
| `momento_puro` | L08 prueba sigma≥0 bajo su guarda A1<r², pero la caja tiene sigma<0 |
| `coste_del_corte` | i≥max(floor,T+j−psi(x)) supera el techo cap |
| `densidad_del_cruce` | i+xyL≤P contradice sus extremos inferiores |
| `varianza` | El mínimo en n≥0 de 4n²+[4(r−q)−B]n supera r sigma, B=(s−2kp)_+; o su cota V<0 |
| `energia_negativa` | Se obtiene Jbar≤J<0, imposible por J_b≥0 |
| `vecindad` | La compra centrada en una raíz, descrita debajo, contradice el precio t−C0 |
| `covarianza` | Cov(d,c)≤V+(h−t−r)_+sqrt(V)/2 pero el precio fuerza una cantidad mayor |
| `corte_dos_referencias` | El coste esperado uniforme de L16–L17 es menor que el corte óptimo original |
| `mitad_del_corte` | L16–L17 y L21 contradicen beta≥T con acoplamiento en L |
| `raiz_por_grado` | L16, L18 y sesgos dan coste esperado menor que el mínimo original |
| `mitad_raiz_por_grado` | Los mismos límites contradicen L21 |
| `minimo_comun` | TODAS las ocho piezas de m contradicen mínimo de corte o L21 |

Detalles adicionales necesarios para reconstruir esas rutas:

1. Con n=E(q−d)_+, L08 da V≤r sigma+B n, B=(s−2kp)_+, y Cauchy
   da 4n(n+r−q)≤V. La bisección se realiza en la rama creciente y conserva
   una cota superior de n; Jbar≤(r delta+C_+n)/h, delta=h/2−t.
2. Para la ruta `vecindad`, E_pi(1−s_b)≥D0=1−(P−floor)/(xy).
   Si D0>0 existe b con J_b/(1−s_b)≤J/D0. Si mu−q dmax>J/D0,
   necesariamente s_b>q (si s_b≤q, J_b≥mu−dmax s_b contradice la razón).
   También 1−s_b>q. Con probabilidades s_b y 1−s_b, tomar q/s_b de S_b
   o q/(1−s_b) de su complemento: cuota q exacta, baricentro q y energía
   media q²J_b/(1−s_b). El precio implica t−C0≤qJ/D0.
3. Si r≥q, g=c−d≥0; en d≥r se tiene g≤(h−t−r)_+. Por media cero de d−r,
   E(d−r)_+≤sqrt(V)/2 y Cov(d,c)≤V+(h−t−r)_+sqrt(V)/2. L12 integrada
   obliga Cov(d,c)≥r(t−C0)−C_+n. C0 usa cuadrados sólo cuando ambos
   lados que se comparan tienen el signo necesario.
4. Apos=E_nu(h_v)_+ se puede acotar por
   2delta_+/h+Pr(d<q)+2E(c0−c)/h, usando Cantelli sólo cuando r>q.
   La alternativa más fuerte, válida para c0 físico por L12, es
   Apos≤2[min(1,alpha/y)delta_++(C_++t_+)n/q]/h.
   La identidad E|h|=1−2L+2Apos es exacta. La cota
   Jbar≤r(1/2−L)+sqrt(V E|h|)/2 viene de h²≤|h| y Cauchy.
5. Retirar q de S_b cuando s_b≥q da s s_b≥mu−J_b. Si s_b<q,
   J_b≥mu−dmax s_b. Bajo s>0 y mu−q dmax>0, se deduce
   |m_b|≤sigma_+/s+kb J_b, con
   kb=max(2/s,1/mu,(1−2q)/(mu−q dmax)). Así M≤sigma_+/s+kb J.
   La maximización del cociente en s_b∈[0,q] se realiza en un extremo.
6. Para el corte uniforme,
   G_X≥max(0,4a²/(xy),a−3xM/32,
   a(1−sqrt(V)/r)−3xJ/(16r)). La primera cota no nula usa
   d_X≤ys_b y Cauchy; las otras la identidad de m_b y d_X≤3/16.
   La cota mejorada G_X≥a(1−v)−3x kb J/32 usa v=sigma_+/s.
7. Para la raíz por grado,
   E_{nu_d}|h|≤min(1,(4Jplus+2J)/r),
   Jplus=(mu delta_++C_+n)/h. Sale de E_{nu_d}h=−2Jbar/r
   y del precio puntual sobre U. La estimación de X heredada
   B_X≤3xJ/16 se puede mejorar mediante L19–L20.

Todas estas cotas usan los denominadores sólo con guardas positivas, y dejan
sigma y delta de signo libre. Los controles históricos del umbral 0,0248 que
deducían jh≥T y sigma,delta≥0 no se importan sin su premisa.

## 7. Última comprobación racional y ensamblaje

### L23. Consumidor físico de las dos cotas duales

Suponer Jbar≤J y B_w≤B. Por L16–L20,

\[
E i_*\le {B_X\over r}+y^2J+{xyL\over2}
-{xy\over4}(\mathcal P-MB)=:\mathcal C,
\quad E\omega\le\min(1,yM+xB).
\]

Necesariamente i≤C por optimalidad y, por L21,
2T≤C+max_{0≤z≤zmax}[(E(w)−4T)z−2Tz²]. En C2, para cada una de
96 piezas cerradas [m0,m1] de [0,J], el numerador espectral usa
r_low−2m1−4J>0 y el denominador r_high(1−2m0/dmax_high)>0.
La división es en la dirección correcta. La cota del cruce usa techo de
E(w) y floor del coste original; separar la resta del descuento según su
signo evita invertir una desigualdad con un factor negativo. Sólo si TODAS
las piezas admisibles contradicen una de las dos necesidades se excluye
la caja. Una sola pieza sobreviviente hace que el consumidor falle.

### L24. Supremos duales continuos y fronteras

En cada rama d≤q/d≥q y W≤1/2/W>1/2, el funcional es P2(d)+A1(d)W.
Con A1≥0, cada cota superior admisible de W proporciona por separado un
mayorante, y se puede elegir el menor. Con A1≤0 se usan cotas inferiores.
Si cambia de signo, evaluar por intervalos exteriores y subdividir.
La cota (D) se usa multiplicando primero por hd>0, sólo si d_low>0;
genera un polinomio de grado a lo sumo tres. Cuando el mayorante de ese
polinomio es negativo se divide por el MAYOR extremo de hd; si es positivo,
por el MENOR. Esto explica las ramas de signo de C3.

Los intervalos [0,q_low], [q_low,q_high], [q_high,dmax_high] cubren todos
los grados. En la banda central w=(q−d)_+ se encierra por intervalos.
W=1/2 pertenece a la rama sin penalización Kd: la rama alta puede también
evaluarse en ese límite para acotar su supremo unilateral, pero no sustituye
a la rama baja que cubre la igualdad. Los aislados se incluyen en d=0.

Para un polinomio p(d) sobre [l,u], sustituir d=l+(u−l)t. Si los
coeficientes en potencias de t son c_j, los coeficientes de Bernstein
son b_k=Σ_{j≤k}c_j binom(k,j)/binom(n,j). Como las funciones base
son no negativas y suman uno, p(d)≤max b_k en TODO el intervalo.
La misma fórmula con coeficientes racionales encerrados conserva el
mayorante. No es una prueba en una malla de puntos.

### L25. Intervalos centrados y modo rápido

En x≥3/8 se tiene psi(x)≤3/128<T; por eso j_high=I+psi(x)−T sin
min no suave. C4 trata x,zeta,L como variables y i_+ como constante
en la garantía de precio. Mantiene recinto usual, recinto del valor en
el centro y recintos de las tres derivadas. El teorema del valor medio
en la caja convexa da f(B)⊂f(center)+Σ_i ∂_if(B)[−rho_i,rho_i].
Intersectar con el recinto usual es válido. La variable auxiliar de grado
se fija al aplicar el teorema; después se une sobre todos sus valores,
también cuando el grado físico depende de parámetros.

La regla de cociente exige denominador estrictamente positivo; la regla
de potencias pares incluye cero si el intervalo lo cruza. El modo rápido
recombina Bernstein en centros y derivadas antes de tomar intervalos.
Sus pesos son no negativos porque 0≤l≤u y se obtienen expandiendo cada
monomio. Cada coeficiente de Bernstein se encierra por valor central
+ radios por recintos de sus derivadas, y se intersecta con el cálculo
usual. El modo rápido exige `centered=true`, que exige `upper_price=true`
y la raíz x≥3/8. No es evaluación flotante ni reflexión Lean.

### L26. Cobertura del bosque y final de la contradicción

C5 reconstruye las dos raíces de L10, sin aceptar las cajas propuestas
por el productor como autoridad. Una instrucción `split` parte por la
mitad racional un único eje y añade ambos hijos cerrados; no se pierde
la frontera. Cada hoja debe pasar una ruta de L22, L15 o L23–L25.
`refinamiento_previo` sólo se admite con TODO i∈[1/25,2/47] y L∈[0,1];
C1 conserva ambos hijos de cada bisección interna y todas las bandas L.
Al final no puede quedar pila, `open` debe ser null y `pending` vacío.

El certificado histórico declara 198148 eventos y 99075 hojas, desglosadas
en 39177 heredadas, 35315 directas, 4150 refinamientos y 20433 dobles
duales, con 595383 tramos de grado. El lector suma 39177+35315=74492
en `previos`, no contradice ese desglose. Sus hashes canónicos y la nueva
recepción pertenecen al manifiesto/informe del auditor, no a este mapa.

**Implicación final exacta.** Si todos esos eventos son recibidos válidamente,
un contraejemplo beta≥T tendría parámetros en una raíz por L01–L10,
recorrería hijos que conservan su punto y llegaría a una hoja cuya desigualdad
es imposible por L11–L25. Contradicción; por tanto beta<T para CADA grafo
finito y pesos reales positivos. No hay argumento de compacidad que
transforme una cota no estricta en estricta. No se deduce una holgura
uniforme cuantitativa por debajo de T. El valor 1/50 sigue abierto.

## 8. Registro de riesgos, auditoría y formalización

| Riesgo | Evidencia o reparación en este mapa | Obligación restante |
|---|---|---|
| Teoremas externos mal normalizados | L05 distingue binomial, n², rho=2E y n grande | Confirmación primaria/edición por integrador |
| Completación asumida sin prueba | L03–L04 reconstruidas y fuente extraída/hash | Revisión adversarial separada de derivación |
| i≤1/25 deducido con constantes de otro umbral | L08–L09 y nuevo control racional de 512 intervalos | Auditoría del pequeño script y prueba |
| jh≥T o sigma≥0 impuestos globalmente | L08, L22 conservan guardas locales y signos libres | Revisión de todas las rutas efectivamente usadas |
| Reponderación cambia objeto | L06 sólo rebaja techo de E(w); momentos siguen originales | Ninguna transferencia extra permitida |
| Cuota esperada en lugar de exacta | L11–L12 y L21 dan cuota exacta por realización | Formalizar esas construcciones |
| Independencia de referencias oculta | L16 especifica ley producto pi×nu_d | No asumir independencia de d y W |
| Denominadores nulos, aislados | L08, L11–L12, L18, L20, L23 | Comprobación de guardas del código completo |
| Numerador elevado al cuadrado con signo desconocido | L18/L23 exigen r>6J y dmax>2J | Preservar esas guardas en Lean |
| Fronteras W=1/2, d=q, x=3/8 | L10, L24–L25 incluyen las dos ramas pertinentes | Auditoría independiente del comprobador |
| Sólo un subárbol o un prefijo válido | L26 exige dos raíces y pila vacía | Nueva recepción de todo certificado |
| Formalización final tautológica | Ningún lema aquí se declara compilado | Consultar FORMALIZATION_STATUS del agente Lean |
| Novedad o estado editorial exagerados | Se atribuyen antecedentes y publicación BCL exacta | Búsqueda primaria actual y revisión humana |

**Primer fallo preciso:** ninguno establecido en el ámbito analítico
reconstruido. **No** se convierte la ausencia de un fallo hallado en recepción
computacional total ni aprobación editorial. La recepción independiente
posterior sí comprobó los recuentos terminales completos, las dos raíces,
SHA y pila vacía; por eso49/2000 alcanza INTERNALLY_VERIFIED en su ámbito.
Esto no cambia el GOAL global1/50, que permanece abierto.

Prioridades Lean: L01/definiciones y energía no orientada; L07 identidades
de sumas; L11–L12 factibilidad/precio; L13–L15 momentos y duales; L21
conversión; L24 Bernstein/intervalos; L26 cobertura; después L17–L18 y
L04. BCL seguiría dependencia externa explícita incluso con todo lo demás
formalizado. No se han añadido axiomas ni datos como teoremas Lean.

## Addendum G01. Estimación finita de Gram sobre signos opuestos

**Enunciado e hipótesis:** V,B finitos,ν_v,p_b≥0 reales y g_bv reales;
K_uv=Σ_b p_b g_bu g_bv. Si ε_v=±1 y A_uv=0 para signos iguales, entonces
(Σ_uvν_uν_v A_uvK_uv)²≤(Σ_uvν_uν_v A_uv²)(Σ_uvν_uν_v K_uv²)/2.
Ambos sumatorios son ordenados. No exige simetría de A, masa uno ni
independencia de ε respecto a los datos de Gram.

**Prueba:** la expansión finita de ΣνuνvεuεvK_uv² es
Σ_bc p_bp_c(Σ_vν_vε_vg_bvg_cv)²≥0. Por tanto2Ncross≤Ntotal.
El soporte de A reduce su producto al bloque cruzado; Cauchy ponderado
concluye. K es simétrico, por lo que ese producto es la traza ponderada.
No se divide por pesos/normas; cubre ceros, conjuntos vacíos y lados de
masa cero. La hipótesis p≥0 es necesaria y tiene un control exacto fuera
de ámbito, que no refuta el lema ni el problema de grafos.

**Dependencias y uso:** sólo álgebra finita y Cauchy; alimenta L17/L18.
Para K', los vectores de Gram son (d_v/r)^(1/4)S_bv; B' conserva soporte
cruzado. Se conservan traza, ambas cotas de normas, aislados,0≤m≤J,
r>6J y dmax>2J. Ningún predicado o certificado cambia.

**Auditoría/Lean:** GRAM_FACTOR_AUDIT.md:VALID_WITH_SCOPE, ningún primer
fallo local; la prueba universal es algebraica, no los cuatro controles.
Fuentes/preservación en GRAM_INTEGRATION_v0001.json. Lean: el sello C13
incluye finite_gram_factor_two y auditoría semántica addendum15,100/66.
No acredita la pureza gráfica completa, las trazas ni las normas de la
conjugación: sólo el lema finito exacto, con pesos reales y todos sus ceros.
