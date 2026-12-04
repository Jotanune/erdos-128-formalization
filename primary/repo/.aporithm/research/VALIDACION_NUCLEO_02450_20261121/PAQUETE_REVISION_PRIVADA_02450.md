# Paquete Privado de Revisión Matemática Humana — Cota Universal $\beta(G, w) < \frac{49}{2000}$ en Erdős 128

> **AVISO DE CONFIDENCIALIDAD Y ALCANCE:**
> Este documento es un **paquete privado de trabajo para revisión matemática humana especializada** en combinatoria extremal. **NO** es un artículo para envío editorial ni una publicación intermedia. La demostración aquí expuesta ha sido reconstruida y verificada internamente (aritmética racional exacta, cobertura geométrica del árbol de $99.075$ hojas, formalización parcial en Lean 4 de $100$ declaraciones y verificador independiente sin módulos compartidos), pero **NO** ha sido revisada todavía por un matemático humano externo. El objetivo permanente del proyecto sigue siendo demostrar la conjetura completa de Erdős 128 al umbral exacto $1/50$.

---

## 1. Enunciado Exacto del Teorema

Sea $G = (V, E)$ un grafo finito simple ($V \neq \emptyset$, sin lazos ni aristas múltiples) libre de triángulos ($\text{TF}$). Sea $w : V \to (0, \infty)$ una familia de capacidades positivas normalizadas tales que
\[
\sum_{v \in V} w_v = 1.
\]
El **polítopo de mitades físicas** de $(G, w)$ es el compacto convexo no vacío
\[
Q(w) \;:=\; \Bigl\{ f : V \to \mathbb{R} \;\Big|\; 0 \le f_v \le w_v \ \, (\forall v \in V), \quad \sum_{v \in V} f_v = \frac{1}{2} \Bigr\}.
\]
La **energía no orientada** de un perfil $f \in Q(w)$ (donde cada arista no orientada $\{u, v\} \in E$ se cuenta exactamente una vez) y el **mínimo energético** $\beta(G, w)$ se definen por
\[
E_G(f) \;:=\; \sum_{\{u, v\} \in E} f_u f_v \;=\; \frac{1}{2} \sum_{u \in V} \sum_{v \in N_G(u)} f_u f_v, \qquad \beta(G, w) \;:=\; \min_{f \in Q(w)} E_G(f).
\]

**Teorema Universal Interno ($\beta < 49/2000$).**
*Apoyándose explícitamente en el Teorema 1.2(a,b) de Balogh–Clemen–Lidický (2021) para el coste de bipartización de grafos ordinarios libres de triángulos de orden suficientemente grande, todo grafo finito simple libre de triángulos $G = (V, E)$ con capacidades positivas normalizadas $w$ satisface la desigualdad estricta*
\[
\beta(G, w) \;<\; T \;:=\; \frac{49}{2000} \;=\; 0.02450.
\]
*Como corolario discreto inmediato (tomando $w_v = 1/n$ en cualquier grafo simple $\text{TF}$ de orden $n \ge 1$ y restringiendo a un perfil extremo con a lo sumo un vértice fraccionario), todo grafo finito simple libre de triángulos de orden $n$ contiene un conjunto de $\lfloor n/2 \rfloor$ vértices que induce estrictamente menos de $\frac{49}{2000}\, n^2$ aristas.*

---

## 2. Arquitectura y Demostración Autocontenida (Cadena `L01`–`L26` y `G01`)

La demostración procede por reducción al absurdo: se fija un grafo finito simple libre de triángulos $(G, w)$ con $\sum_{v \in V} w_v = 1$, $w_v > 0$, y se supone que
\[
\beta(G, w) \;\ge\; T \;=\; \frac{49}{2000}.
\]

### Bloque I — Compacidad, Transferencia y Completación por Independencia (`L01`–`L06`)

1. **`L01` (Compacidad y reducción a perfiles extremos):**
   $Q(w)$ es compacto y no vacío ($w/2 \in Q(w)$) y $E_G$ es continua, por lo que $\beta(G, w)$ se alcanza. Si un perfil $f \in Q(w)$ tiene dos vértices fraccionarios $u \neq v$ ($0 < f_u < w_u$, $0 < f_v < w_v$), variar $(f_u, f_v) \mapsto (f_u + t, f_v - t)$ conserva la masa $1/2$ y produce $E_G(f(t)) = E_G(f) + c_1 t - \mathbf{1}_{\{u,v\}\in E}\, t^2$, que es afín o estrictamente cóncava; por tanto, no aumenta en alguno de los extremos del intervalo factible, saturando al menos una coordenada. Iterando, $\beta(G, w)$ se alcanza en un punto con a lo sumo una coordenada fraccionaria. (Verificado también que eliminar vértices de peso cero preserva $Q(w)$ y $E_G$).

2. **`L02` (Blow-up racional de gemelos) y `L05` (Transferencia desde BCL 2021):**
   Para $(G, w)$, sea el **coste mínimo de bipartización ponderada**
   \[
   i(G, w) \;:=\; \min_{X \subseteq V} \bigl( E_G(w\mathbf{1}_X) + E_G(w\mathbf{1}_{V \setminus X}) \bigr), \qquad \rho(G, w) \;:=\; 2 E_G(w).
   \]
   - **Entrada externa (Balogh–Clemen–Lidický 2021, Teorema 1.2(a,b)):** Para todo grafo simple ordinario libre de triángulos $H$ de orden $n$ suficientemente grande ($n \ge n_0$), existe una partición $V(H) = X \sqcup Y$ tal que $e_H(X) + e_H(Y) \le \frac{1}{23.5} n^2 = \frac{2}{47} n^2$; y si además $e(H) \ge \frac{3197}{10000}\binom{n}{2}$, existe una partición con $e_H(X) + e_H(Y) \le \frac{1}{25} n^2$.
   - **Transferencia a pesos reales (`L05`):** Si $w_v = k_v / N$ es racional ($k_v \in \mathbb{Z}_{>0}$, $\sum_v k_v = N$), para cualquier múltiplo entero $m \ge 1$ el blow-up independiente $G^{(m k)}$ de orden $n = mN$ (donde cada $v$ se reemplaza por un conjunto independiente $I_v$ de $m k_v$ gemelos) es simple y libre de triángulos. Para cualquier corte de $G^{(mk)}$, fijadas las demás clases $I_u$ ($u \neq v$), el número de aristas monocromáticas incidentes a $I_v$ es **afín** en $|S \cap I_v|$ porque $I_v$ es independiente; por tanto, puede moverse cada clase $I_v$ íntegra a un lado sin aumentar el coste del corte, lo que demuestra $i(G^{(mk)}, u_{\text{unif}}) = i(G, w)$. Además, $e(G^{(mk)}) / \binom{mN}{2} = \frac{mN}{mN - 1} \rho(G, w) > \rho(G, w)$. Tomando $m$ suficientemente grande para que $mN \ge n_0$, `BCL 1.2(a,b)` implica para todo $w$ racional:
     \[
     i(G, w) \;\le\; I \;:=\; \frac{2}{47}, \qquad \text{y} \qquad \rho(G, w) > R := \frac{3197}{10000} \implies i(G, w) \le \frac{1}{25}.
     \]
     Como $i(G, w) = \min_{X \subseteq V} (E_G(w\mathbf{1}_X) + E_G(w\mathbf{1}_{V\setminus X}))$ es el mínimo de $2^{|V|}$ polinomios continuos en $w$ y la condición $\rho(G, w) > R$ es abierta, por densidad de $\mathbb{Q}_{>0}^{|V|}$ ambas propiedades se extienden a todo vector de capacidades reales positivas normalizadas $w$. En lo sucesivo se utiliza su contraposición exacta:
     \[
     i(G, w) > \frac{1}{25} \implies 2 E_G(w) = \rho(G, w) \le R = \frac{3197}{10000} \iff E_G(w) \le \frac{R}{2} = \frac{3197}{20000}.
     \]

3. **`L03` (Mantel ponderado) y `L04` (Completación por independencia):**
   - **Mantel ponderado (`L03`):** Para todo grafo libre de triángulos y todo vector no negativo $z \ge 0$ con $\sum_{v \in V} z_v = m$, se cumple $E_G(z) \le m^2 / 4$ (demostrado por inducción en el soporte: si $\{u, v\} \notin E$ con $z_u, z_v > 0$, la energía es afín al transferir masa entre $u$ y $v$, reduciendo el soporte hasta un clique de tamaño $\le 2$).
   - **Completación (`L04`):** Sea $\alpha(G, w) := \max \{ w(I) : I \subseteq V \text{ independiente} \}$. Si existe un independiente $I$ de masa $a = w(I) \ge 1/2$, tomar $\frac{1}{2a} w\mathbf{1}_I \in Q(w)$ da energía $0 < T$. Si $a \in [1/3, 1/2]$, sea $R = V \setminus I$ ($w(R) = 1 - a$) y sea $g^\star \le w\mathbf{1}_R$ un perfil de masa $1/2 - a$ en $R$ que minimiza $E_G(g) + \sum_{\{u,v\}\in E(I,R)} w_u g_v$. Por `L03`, $E_G(g^\star) =: (1/2 - a)^2 u$ con $u \in [0, 1/4]$, y comparando con la fracción uniforme $\frac{1/2-a}{1-a} w\mathbf{1}_R$ se acota la interacción cruzada. Evaluando el mínimo entre la completación directa $w\mathbf{1}_I + g^\star$ y la compra reescalada en el soporte restante (reconstruido íntegramente en `MAPA_COMPLETO_DE_LA_PRUEBA.md` §3, `L04`), se obtiene para todo $a \in [1/3, 1/2]$:
     \[
     \beta(G, w) \;\le\; \psi(a) \;:=\; \begin{cases} \psi_1(a) = \frac{3}{2}a^2 - \frac{5}{4}a + \frac{9}{32}, & a \in [1/3, 3/8], \\[4pt] \psi_2(a) = \frac{1}{2}a\bigl(\frac{1}{2} - a\bigr), & a \in [3/8, 1/2]. \end{cases}
     \]
     Ambas ramas son estrictamente decrecientes en $[1/3, 1/2]$ y coinciden con derivada continua en $a = 3/8$, donde $\psi(3/8) = 3/128 = 0.0234375 < 49/2000$. Bajo $\beta(G, w) \ge T = 49/2000$, como
     \[
     T - \psi_1\Bigl(\frac{3673}{10000}\Bigr) \;=\; \frac{49}{2000} - \frac{4897787}{200000000} \;=\; \frac{2213}{200000000} \;>\; 0,
     \]
     queda forzado globalmente
     \[
     \alpha(G, w) \;<\; A \;:=\; \frac{3673}{10000} \;<\; \frac{3}{8}.
     \]

---

### Bloque II — Parámetros del Corte Óptimo y Reducción Regional $i \le 1/25 \implies \beta \le 3/125$ (`L07`–`L10`)

4. **`L07` (Corte óptimo y leyes normalizadas en las orillas):**
   Fijemos una bipartición $V = X \sqcup Y$ que alcance el mínimo $i = i(G, w) = E_G(w\mathbf{1}_X) + E_G(w\mathbf{1}_Y)$, con masas $x = w(X) \le y = w(Y) = 1 - x$, energías internas $a = E_G(w\mathbf{1}_X)$, $j = E_G(w\mathbf{1}_Y)$, $i = a + j$, y energía cruzada $E_G(w\mathbf{1}_X, w\mathbf{1}_Y) =: x y L$ ($L \in [0, 1]$), de modo que $E_G(w) = i + xyL$.
   Definimos las leyes de probabilidad $\nu := \frac{w|_Y}{y}$ en $Y$ y $\pi := \frac{w|_X}{x}$ en $X$, y los parámetros:
   \[
   p := \frac{1}{2y}, \quad q := 1 - p = \frac{y - 1/2}{y}, \quad h := \frac{x}{y}, \quad \mu := \frac{j}{y^2} = E_G(\nu), \quad r := 2\mu, \quad k := 4T = \frac{49}{500}.
   \]
   Para cada $v \in Y$, su grado interno normalizado en $Y$ es $d_v := \nu(N_Y(v))$, su segundo grado vecinal es $e_v := \sum_{u \in N_Y(v)} \nu_u d_u$, y su grado cruzado hacia $X$ es $c_v^0 := \frac{w(N_X(v))}{y} =: h W_v$, donde $W_v := \frac{w(N_X(v))}{x} \in [0, 1]$ tiene media $\mathbb{E}_\nu[W] = L$.
   - Por Fubini en sumas finitas: $\mathbb{E}_\nu[d] = r = 2\mu$ y $\mathbb{E}_\nu[e] = \mathbb{E}_\nu[d^2]$.
   - Por minimalidad del corte $X \sqcup Y$ al mover un solo vértice $v \in Y$ a $X$: $d_v \le c_v^0 = h W_v$.
   - Como $G$ es libre de triángulos, $N_Y(v)$ es un conjunto independiente en $Y$, luego $w(N_Y(v)) = y d_v \le \alpha(G, w) < A \implies d_v \le d_{\max} := \frac{A}{2y}$ (de hecho $d_v \le A/y$, y en las aristas de $Y$ la ausencia de triángulos en $X$ fuerza $W_u + W_v \le 1$).
   - Al borrar las aristas internas de $X$ (coste $a = i - j$), $X$ pasa a ser un independiente de masa $x$ en el grafo resultante $G'$, por lo que aplicar `L04` a $G'$ y restaurar las aristas de $X$ entrega la **desigualdad de completación del corte**:
     \[
     \beta(G, w) \;\le\; a + \psi(x) \;=\; i - j + \psi(x) \quad \Longrightarrow \quad j \;\le\; \min\bigl(i,\; i + \psi(x) - T\bigr).
     \]
   - Asimismo, tomar la mitad proporcional $\frac{1}{2y} w\mathbf{1}_Y = y p \nu \in Q(w)$ cuesta $y^2 p^2 \mu = \frac{j}{4y^2} \ge T \implies j \ge 4 T y^2 \iff \mu \ge 4T = k$.

5. **`L08` (Dos perfiles puros en $Y$) y `L09` (Exclusión de toda la rama $i \le 1/25$):**
   Para cualquier $v \in Y$, $N_Y(v)$ es independiente de $\nu$-masa $d_v$:
   - Si $d_v \le q = 1 - p$, el perfil $f_{\text{low}} := \frac{p}{1 - d_v} \nu \mathbf{1}_{Y \setminus N_Y(v)}$ tiene $\nu$-masa $p$ y energía $\bigl(\frac{p}{1-d_v}\bigr)^2 (\mu - e_v)$. Como $y f_{\text{low}} \in Q(w)$ tiene energía $y^2 E_G(f_{\text{low}}) \ge T = k y^2 p^2$, cancelar $p^2 > 0$ da
     \[
     e_v \;\le\; \mu - k(1 - d_v)^2 \qquad (\forall v \in Y \text{ con } d_v \le q).
     \]
   - Si $d_v \ge q > 0$, el perfil $f_{\text{high}} := \nu - \frac{q}{d_v} \nu \mathbf{1}_{N_Y(v)}$ tiene $\nu$-masa $1 - q = p$ y energía $\mu - \frac{q}{d_v} e_v \ge k p^2$, de donde
     \[
     e_v \;\le\; s\, d_v, \qquad s \;:=\; \frac{\mu - k p^2}{q} \;=\; \frac{j - T}{y^2 q} \qquad (\forall v \in Y \text{ con } d_v \ge q).
     \]
   Promediando el máximo puntual de estas dos cotas sobre $v \sim \nu$ y usando $\mathbb{E}_\nu[e] = \mathbb{E}_\nu[d^2] \ge (\mathbb{E}_\nu[d])^2 = r^2 = 4\mu^2$ y Cauchy–Schwarz en cada rama se deduce que $r^2 \le \max\bigl(A_1(\mu, k),\; A_2(s, r)\bigr)$ con
   \[
   A_1(\mu, k) \;:=\; \mu - k + \frac{(k + \mu)^2}{1 + k}, \qquad A_2(s, r) \;:=\; \frac{(s + r)^2}{4}.
   \]
   En particular, siempre que $A_1(\mu, k) < 4\mu^2 \iff F(\mu, k) := \frac{-(3+4k)\mu^2 + (1+3k)\mu - k}{1+k} < 0$, queda forzado $A_2(s, r) \ge r^2 \implies s \ge r \iff j h \ge T$.
   - **Demostración analítica de `L09` ($i \le 1/25 \implies \beta \le 3/125 < 49/2000$):**
     Supongamos $i \le I_0 := 401/10000$ y $\beta \ge b \ge b_0 := 3/125 = 0.02400$.
     Si $x \le 1/3$, entonces $y \ge 2/3$ y $b \le \frac{j}{4y^2} \le \frac{9}{16} i \le \frac{9}{16}\cdot\frac{1}{25} = \frac{9}{400} = 0.0225 < b_0$. Si $x = 1/2$, el lado más barato cuesta $\le i/2 \le 1/50 < b_0$.
     Para $x \in [1/3, 1/2)$, se tiene $\mu \le \min(I_0, I_0 + \psi(x) - b_0)/(1-x)^2 \le M_0 := 203/2000$ (verificado exactamente en tres tramos con $c_0 = 371/1000$: en $x \le c_0$ el margen es $115123/2000000000 > 0$; en $[c_0, 3/8]$ la cuadrática cóncava $Q_1$ vale $192123/2000000000 > 0$ y $71/640000 > 0$ en los extremos; en $[3/8, 1/2]$ la cuadrática convexa $Q_2$ alcanza su mínimo racional en el interior con valor $439/4010000 > 0$).
     Para $k_0 = 4b_0 = 12/125$ y $\mu \in [0, M_0]$, $\frac{\partial F}{\partial \mu}(\mu, k_0) \ge \frac{75131}{125000(1+k_0)} > 0$ y $F(M_0, k_0) = -\frac{65407}{548000000} < 0$. Como $\frac{\partial F}{\partial k} = -\frac{(1-\mu)^2}{(1+k)^2} \le 0$, se cumple $F(\mu, 4b) < 0$ y por tanto $j h \ge b$, es decir $j \ge \frac{1-x}{x} b$. Sumando $b \le i - j + \psi(x)$ se elimina $j$:
     \[
     \frac{b}{x} \;=\; b + \frac{1-x}{x} b \;\le\; i + \psi(x) \quad \Longrightarrow \quad b \;\le\; x\bigl(i + \psi(x)\bigr).
     \]
     Cuando $i \le 1/25$:
     - En $x \in [1/3, 3/8]$, $x(1/25 + \psi_1(x))$ es estrictamente convexo (segunda derivada $9x - 5/2 \ge 1/2 > 0$) y en los extremos vale $b_0 - 1/4000 < b_0$ y $b_0 - 27/128000 < b_0$.
     - En $x \in [3/8, 1/2]$, se cumple la **identidad polinómica exacta**:
       \[
       \frac{3}{125} - x\Bigl(\frac{1}{25} + \frac{1}{2}x\bigl(\tfrac{1}{2} - x\bigr)\Bigr) \;=\; \Bigl(x - \frac{2}{5}\Bigr)^2 \Bigl(\frac{x}{2} + \frac{3}{20}\Bigr) \;\ge\; 0.
       \]
     Luego $i \le 1/25 \implies \beta(G, w) \le 3/125 = 0.02400 < 49/2000 = T$. Por consiguiente, bajo $\beta(G, w) \ge T = 49/2000$, queda demostrado que
     \[
     \frac{1}{25} \;<\; i(G, w) \;\le\; I \;=\; \frac{2}{47}, \qquad \text{y por } \text{L05}, \qquad E_G(w) \;\le\; \frac{R}{2} \;=\; \frac{3197}{20000}.
     \]

6. **`L10` (Reducción a las dos cajas raíz canónicas):**
   Como $i \le I = 2/47$:
   - Si $x \le 1/3$, entonces $\beta \le \frac{9}{16} I = \frac{9}{376} < \frac{49}{2000}$ (margen exacto $T - \frac{9}{16}I = \frac{53}{94000} > 0$).
   - Si $x = 1/2$, entonces $\beta \le \frac{I}{2} = \frac{1}{47} < \frac{49}{2000}$ (margen exacto $T - \frac{I}{2} = \frac{303}{94000} > 0$).
   - Si $x \in [23/50, 1/2]$, entonces $4T(1-x)^2 > I + \psi_2(x) - T$, pues la función $g(x) := 4T(1-x)^2 + T - I - \psi_2(x)$ cumple $g(23/50) = \frac{38881}{29375000} > 0$, $g'(23/50) = \frac{651}{6250} > 0$ y $g''(x) = 8T + 1 > 0$, lo que hace vacíos los intervalos $[j_{\text{lo}}, j_{\text{hi}}]$.
   Parametrizando $j = (1 - z)\, 4 T y^2 + z \min(I, I + \psi(x) - T)$ con $z \in [0, 1]$, todo hipotético contraejemplo a $\beta(G, w) < 49/2000$ tiene su vector de parámetros $(x, z, i, L)$ dentro de la unión de las **dos cajas raíz 4D**:
   \[
   \mathcal{R}_0 := \Bigl[\frac{1}{3}, \frac{3}{8}\Bigr] \times [0, 1] \times \Bigl[\frac{1}{25}, \frac{2}{47}\Bigr] \times [0, 1], \qquad
   \mathcal{R}_1 := \Bigl[\frac{3}{8}, \frac{23}{50}\Bigr] \times [0, 1] \times \Bigl[\frac{1}{25}, \frac{2}{47}\Bigr] \times [0, 1].
   \]

---

### Bloque III — Tres Momentos en $Y$ y Dualidad Débil Continua (`L11`–`L15`)

7. **`L11`–`L13` (Los tres momentos $M_1, M_2, M_3$ y la cota puntual de campo $D$):**
   Sea $V_v := d_v - r$ ($\mathbb{E}_\nu[V] = 0$) y $u_v := (q - d_v)_+ = \max(q - d_v, 0)$.
   - **Momento $M_1$ (`L08`/`L13`, formalizado en Lean 4 `OriginalMoment.lean`):** Para todo $v \in Y$, las dos cotas puras de `L08` se unifican exactamente como
     \[
     e_v \;\le\; s\, d_v + H(d_v), \qquad H(d) \;:=\; (s - 2kp)(q - d)_+ - k(q - d)_+^2,
     \]
     sin salto en la frontera común $d = q$. Integrando respecto a $\nu$ y usando $\mathbb{E}_\nu[e] = \mathbb{E}_\nu[d^2] = r^2 + \mathbb{E}_\nu[V^2]$ y $\sigma := s - r = \frac{j(1-2q) - T}{y^2 q}$:
     \[
     r\sigma + \mathbb{E}_\nu\bigl[H(d) - V^2\bigr] \;\ge\; 0. \tag{$M_1$}
     \]
   - **Momento $M_2$ (`L13`, formalizado en Lean 4 `GraphMoment.lean` + `NormalizedMoment.lean`):** Si $\{u, v\} \in E(Y)$, como $G$ es libre de triángulos, $N_X(u) \cap N_X(v) = \emptyset$, luego $W_u + W_v \le 1$. Por tanto, el conjunto de precio alto $U := \{v \in Y : W_v > 1/2\}$ es un **conjunto independiente** en $Y$. Como cada arista de $Y$ incide a lo sumo en un vértice de $U$, $\sum_{u \in U} \nu_u d_u \le E_G(\nu) = \mu$, es decir:
     \[
     \mu - \mathbb{E}_\nu\bigl[d\,\mathbf{1}_{\{W > 1/2\}}\bigr] \;\ge\; 0. \tag{$M_2$}
     \]
   - **Precio de restitución desde $X$ y Momento $M_3$ (`L11`–`L12`):** Para cualquier perfil $g \le \nu$ en $Y$ de $\nu$-masa exactamente $q = 1 - p = \frac{1/2 - x}{y}$, el perfil combinado $f := w\mathbf{1}_X + y g \in Q(w)$ tiene masa total $x + y q = 1/2$ y energía $a + y^2 E_G(g) + y^2 \mathbb{E}_\nu[c^0 g] \ge T$, lo que impone la **desigualdad de precio**:
     \[
     E_G(g) + \mathbb{E}_\nu[c^0 g] \;\ge\; t\, q, \qquad t \;:=\; \frac{T - i + j}{y^2 q}.
     \]
     (Si se reemplaza $i$ por su extremo superior $i_{\text{hi}}$ en una caja, $t$ disminuye y toda desigualdad con $t$ sigue siendo válida a fortiori; ésta es la opción `upper_price`).
     Aplicando este precio a $v \in Y$: sea $Z_v := \sum_{u \in N_Y(v)} \nu_u c_u^0$ (de media $\mathbb{E}_\nu[Z] = \mathbb{E}_\nu[d c^0] = h \mathbb{E}_\nu[d W]$).
     - Si $d_v \ge q$, tomar $g = \frac{q}{d_v} \nu \mathbf{1}_{N_Y(v)}$ ($E_G(g) = 0$) da $\frac{q}{d_v} Z_v \ge t q \implies Z_v \ge t d_v$.
     - Si $d_v < q$, tomar todo $N_Y(v)$ más la fracción $z = \frac{q - d_v}{1 - d_v}$ de $Y \setminus N_Y(v)$ tiene energía $z^2 \mu + z(1-z)e_v$ e interacción $(1-z)Z_v + z h L$. Sustituyendo $e_v \le \mu - k(1-d_v)^2$ y dividiendo por $1 - z = \frac{p}{1 - d_v} > 0$ resulta:
       \[
       Z_v \;\ge\; t d_v - C(q - d_v)_+ + k(q - d_v)_+^2, \qquad C \;:=\; \frac{h L + \mu - t - k p^2}{p} \;=\; \frac{h L + (j - T)/y^2 - t}{p}.
       \]
     Integrando respecto a $\nu$ se obtiene el tercer momento:
     \[
     \mathbb{E}_\nu\bigl[h d W - t d + C(q - d)_+ - k(q - d)_+^2\bigr] \;\ge\; 0. \tag{$M_3$}
     \]
     Además, como para cada $u \in N_Y(v)$ se tiene $c_u^0 \le h(1 - W_v)$, se cumple $Z_v \le d_v h(1 - W_v)$, de donde para todo $d_v > 0$:
     \[
     W_v \;\le\; \frac{h - t + \bigl[C(q - d_v)_+ - k(q - d_v)_+^2\bigr]/d_v}{h}. \tag{$D$}
     \]

8. **`L14`–`L15` (Los dos observables $\bar{J}, B_w$ y sus cotas duales y directas):**
   Para cada referencia $b \in X$, el conjunto $S_b := N_Y(b) \subseteq Y$ es independiente (de $\nu$-masa $s_b := \nu(S_b)$) y las aristas internas de $Y$ contenidas en $Y \setminus S_b$ tienen $\nu$-energía $J_b := E_G(\nu \mathbf{1}_{Y \setminus S_b}) = \mu - \sum_{v \in S_b} \nu_v d_v + E_G(\nu \mathbf{1}_{S_b}) = \mu - \sum_{v \in S_b} \nu_v d_v$ (¿cuidado!: como $S_b$ es independiente, cada arista de $Y$ tiene a lo sumo un extremo en $S_b$, luego las aristas de $Y$ incidentes a $S_b$ son exactamente $\sum_{v \in S_b} \nu_v d_v$, y por tanto $J_b = \mu - \sum_{v \in S_b} \nu_v d_v$ exactamente). Promediando $b \sim \pi$ y usando $\mathbb{E}_\pi[\mathbf{1}_{S_b}(v)] = W_v$:
   \[
   \bar{J} \;:=\; \mathbb{E}_\pi[J_b] \;=\; \mu - \mathbb{E}_\nu[d W] \;=\; r\Bigl(\frac{1}{2} - L\Bigr) - \mathbb{E}_\nu\bigl[V(W - L)\bigr].
   \]
   El segundo observable es el sesgo ponderado por grado en $Y$:
   \[
   B_w \;:=\; \mathbb{E}_{\nu_d}\bigl[|2W - 1|\bigr] \;=\; \frac{1}{r}\, \mathbb{E}_\nu\bigl[d\, |2W - 1|\bigr], \qquad \text{donde } (\nu_d)_v := \frac{\nu_v d_v}{r}.
   \]
   - **Cota dual (`L14`):** Para cualesquiera multiplicadores reales $B, K, N \ge 0$ y $a_0, e_0 \in \mathbb{R}$, definiendo el funcional puntual
     \[
     \mathcal{D}(d, W) \;:=\; a_0 V + e_0(W - L) - B V^2 + B H(d) - K d \mathbf{1}_{\{W > 1/2\}} + N\bigl[h d W - t d + C(q - d)_+ - k(q - d)_+^2\bigr],
     \]
     las desigualdades $M_1, M_2, M_3$ y $\mathbb{E}_\nu[V] = \mathbb{E}_\nu[W - L] = 0$ implican $\mathbb{E}_\nu[\mathcal{D}(d, W)] + B r \sigma + K \mu \ge 0$, de donde:
     \[
     \bar{J} \;\le\; r\Bigl(\frac{1}{2} - L\Bigr) + B r \sigma + K \mu + \sup_{(d, W) \in \Omega} \bigl\{\mathcal{D}(d, W) - V(W - L)\bigr\},
     \]
     \[
     r B_w \;\le\; B r \sigma + K \mu + \sup_{(d, W) \in \Omega} \bigl\{\mathcal{D}(d, W) + d\,|2W - 1|\bigr\},
     \]
     donde $\Omega$ es el dominio puntual admisible $d \in [0, d_{\max}]$, $W \in \bigl[d/h,\; \min(1, (\alpha/y - d)/h)\bigr]$ intersectado (para $d > 0$) con la cota ($D$).
   - **Cota directa (`L15`):** En términos de $n := \mathbb{E}_\nu[(q - d)_+]$, la desigualdad $\mathbb{E}_\nu[(d - q)^2] \ge (r - q + n)^2 + n^2$ combinada con $M_1$ fuerza $(4 + k)n^2 + \bigl(4(r - q) - (s - 2kp)\bigr)n \le r\sigma$, acotando $n \le n_{\text{hi}}$ y entregando cotas directas explícitas para $\bar{J}$ y $B_w$ a partir de $M_3$.

---

### Bloque IV — Corte Aleatorio de Dos Referencias, Identidad Finita de Gram y Mínimo Común (`L16`–`L21`, `G01`)

9. **`L16` (Corte aleatorio de dos referencias con ley $\pi \times \nu_d$):**
   Elegimos independientemente una raíz $b \sim \pi$ en $X$ y un pivote $u \sim \nu_d$ en $Y$ (cuando $r > 0$). Definimos signos $\varepsilon_v \in \{-1, +1\}$:
   - Para $v \in Y$: $\varepsilon_v := S_{bv}$, donde $S_{bv} = +1$ si $v \in N_Y(b)$ y $-1$ si $v \notin N_Y(b)$.
   - Para $e \in X$: $\varepsilon_e := - S_{bu} S_{eu}$, donde $S_{eu} = +1$ si $u \in N_Y(e)$ y $-1$ si $u \notin N_Y(e)$.
   Sea $K_{uv} := \mathbb{E}_\pi[S_{bu} S_{bv}]$ el núcleo de correlación en $Y$, $m_b := 1 - 2s_b = -\mathbb{E}_\nu[S_{bv}]$, $h_u := 1 - 2W_u = -\mathbb{E}_\pi[S_{bu}]$.
   - En una arista $\{e_1, e_2\} \in E(X)$, como $G$ es libre de triángulos no puede ocurrir $u \in N_Y(e_1) \cap N_Y(e_2)$, luego $\Pr_{u \sim \nu_d}(\varepsilon_{e_1} = \varepsilon_{e_2}) = 1 - \frac{1}{r}\sum_{u \in N_Y(e_1) \sqcup N_Y(e_2)} \nu_u d_u$. Cuando $e_1 = b$, como $N_Y(b)$ es independiente, $\sum_{u \in N_Y(b)} \nu_u d_u = \mu - J_b$, lo que permite acotar la contribución interna de $X$ por $\frac{1}{r} B_X$ con $B_X := \sum_{b \in X} w_b d_X(b) J_b$.
   - En $Y$, como $S_b = N_Y(b)$ es independiente, las únicas aristas monocromáticas de $Y$ están en $Y \setminus S_b$, aportando $y^2 \mathbb{E}_\pi[J_b] = y^2 \bar{J}$.
   - En las aristas cruzadas $\{e, v\} \in E(X, Y)$, $S_{ev} = +1$, por lo que la arista es monocromática si y sólo si $\varepsilon_e = \varepsilon_v \iff -S_{bu} S_{eu} = S_{bv} \iff S_{bu} S_{bv} = -1$ (cuando $u \in N_Y(e)$, donde $S_{eu} = +1$). Sumando sobre $e \in X, v \in Y$ respecto a $b \sim \pi, u \sim \nu_d$, la energía esperada de las aristas monocromáticas del corte aleatorio $\mathcal{C}_{b,u}$ es exactamente:
     \[
     \mathbb{E}_{\pi \times \nu_d}\bigl[\text{coste}(\mathcal{C}_{b,u})\bigr] \;\le\; \frac{B_X}{r} + y^2 \bar{J} + \frac{x y L}{2} - \frac{x y}{4}\bigl(\mathcal{P} + Q_{\text{cross}}\bigr),
     \]
     donde la **pureza ponderada por grado** es $\mathcal{P} := \mathbb{E}_{\nu_d \times \nu}[K_{uv}^2]$ y el término cruzado $Q_{\text{cross}} := \mathbb{E}_{\pi \times \nu_d}[m_b S_{bu} h_u]$ satisface $|Q_{\text{cross}}| \le M B_w$ con $M := \mathbb{E}_\pi[|m_b|]$, mientras que el desequilibrio absoluto de masa $\omega_{b,u} := |\sum_{z \in V} w_z \varepsilon_z|$ cumple $\mathbb{E}_{\pi \times \nu_d}[\omega] \le y M + x B_w$.

10. **`G01` y `L17`–`L18` (Identidad Finita de Gram y cota inferior de $\mathcal{P}$ con factor $2$):**
    - **Lema Finito de Gram (`G01`, formalizado en Lean 4 `finite_gram_factor_two`):** Sean $V, B$ conjuntos finitos, $\nu_v \ge 0$, $p_b \ge 0$, $g_{bv} \in \mathbb{R}$, $\varepsilon_v \in \{-1, +1\}$, y $K_{uv} := \sum_{b \in B} p_b g_{bu} g_{bv}$. Entonces
      \[
      S \;:=\; \sum_{u, v \in V} \nu_u \nu_v \varepsilon_u \varepsilon_v K_{uv}^2 \;=\; \sum_{b, c \in B} p_b p_c \Bigl(\sum_{v \in V} \nu_v \varepsilon_v g_{bv} g_{cv}\Bigr)^2 \;\ge\; 0.
      \]
      Como $\varepsilon_u \varepsilon_v = +1$ cuando $\varepsilon_u = \varepsilon_v$ y $-1$ cuando $\varepsilon_u \neq \varepsilon_v$, se tiene $S = N_{\text{same}}(K) - N_{\text{cross}}(K) \ge 0 \implies N_{\text{cross}}(K) \le \frac{1}{2} N_\nu(K)$. Por tanto, para toda matriz $A$ soportada únicamente entre signos opuestos ($A_{uv} = 0$ si $\varepsilon_u = \varepsilon_v$), Cauchy–Schwarz da:
      \[
      \Bigl(\sum_{u,v} \nu_u \nu_v A_{uv} K_{uv}\Bigr)^2 \;\le\; \Bigl(\sum_{u,v} \nu_u \nu_v A_{uv}^2\Bigr)\, N_{\text{cross}}(K) \;\le\; \frac{1}{2} N_\nu(A)\, N_\nu(K).
      \]
    - **Aplicación al mínimo común $m := \min_{b \in X} J_b \in [0, \bar{J}]$ (`L18`–`L20`):**
      Sea $b^\star \in X$ la referencia que alcanza $m = \min_{b \in X} J_b$. Demos signo $\varepsilon_v = +1$ a $S_{b^\star}$ y $-1$ a $Y \setminus S_{b^\star}$, y sea $B_Y$ la matriz de adyacencia de las aristas de $Y$ que cruzan entre $S_{b^\star}$ y $Y \setminus S_{b^\star}$ (cuya masa orientada es $r - 2J_{b^\star} = r - 2m$, pues $S_{b^\star}$ es independiente y en $Y \setminus S_{b^\star}$ quedan aristas de energía $m$).
      Como en toda arista $\{u, v\} \in E(Y)$ se tiene $K_{uv} = -1 + 2\Pr_\pi(u, v \notin S_b)$ y $\sum_{\{u,v\}\in E(Y)} \nu_u \nu_v \Pr_\pi(u,v \notin S_b) = \bar{J}$, resulta $-\langle B_Y, K \rangle_\nu \ge r - 2m - 4\bar{J}$.
      Conjugando por $q_v := (d_v / r)^{1/4}$ ($K'_{uv} = q_u q_v K_{uv}$, $B'_{uv} = q_u^{-1} q_v^{-1} (B_Y)_{uv}$ con inverso nulo en aislados $d_v = 0$ donde la fila de $B_Y$ es nula), `G01` aplicado a $A = B'$ y $K'$ junto con $\sqrt{d_u d_v} \le \frac{d_u + d_v}{2} \implies N_\nu(K') \le \mathcal{P}$ y $N_\nu(B') = r \sum_{u,v} \nu_u \nu_v (B_Y)_{uv} (d_u d_v)^{-1/2} \le r \sum_{u,v} \nu_u \nu_v (B_Y)_{uv} / d_u \le r\bigl(1 - \frac{2m}{d_{\max}}\bigr)$ demuestra (bajo las guardas de signo $r > 6\bar{J}$ y $d_{\max} > 2\bar{J}$):
      \[
      \mathcal{P} \;\ge\; \frac{2\bigl(r - 2m - 4\bar{J}\bigr)^2}{r\bigl(1 - 2m / d_{\max}\bigr)}.
      \]
      Simultáneamente, la misma cota inferior $J_b \ge m$ para todo $b \in X$ mejora simultáneamente $B_X \le d_X^{\max} x \bar{J} + \min\bigl(0,\; 2a - d_X^{\max} x\bigr) m$ y el techo de $M = \mathbb{E}_\pi[|m_b|]$ (`L19`–`L20`).

11. **`L21` (Conversión constructiva de cualquier corte en una mitad física, formalizada en Lean 4 `CutHalves.lean`):**
    Para cualquier corte $V = S \sqcup (V \setminus S)$ de masas $\frac{1+\omega}{2}$ y $\frac{1-\omega}{2}$ ($\omega \in [0, 1]$) y coste interno $i_\star = E_G(w\mathbf{1}_S) + E_G(w\mathbf{1}_{V\setminus S})$, sea $\lambda := \frac{1}{1+\omega} \in [1/2, 1]$. Los dos perfiles explícitos
    \[
    f_1 \;:=\; \lambda\, w\mathbf{1}_S, \qquad f_2 \;:=\; w\mathbf{1}_{V \setminus S} + (1 - \lambda)\, w\mathbf{1}_S
    \]
    pertenecen ambos a $Q(w)$ (masa exacta $1/2$ y $0 \le f_r \le w$), y su combinación convexa con pesos $1 - \lambda/2$ y $\lambda/2$ tiene energía media exacta:
    \[
    \Bigl(1 - \frac{\lambda}{2}\Bigr) E_G(f_1) + \frac{\lambda}{2} E_G(f_2) \;=\; \frac{i_\star + \omega\, E_G(w)}{2(1 + \omega)^2}.
    \]
    Por tanto, bajo $\beta(G, w) \ge T$, todo corte de coste interno $i_\star$ y desequilibrio $\omega$ debe cumplir $i_\star \ge i$ (minimalidad del corte original) y $2T(1+\omega)^2 \le i_\star + \omega E_G(w)$, o equivalentemente:
    \[
    i_\star + \bigl(E_G(w) - 4T\bigr)_+\, \omega - 2T\,\omega^2 \;\ge\; 2T.
    \]
    Promediando sobre $(b, u) \sim \pi \times \nu_d$ y usando $\mathbb{E}[\omega^2] \ge (\mathbb{E}[\omega])^2$, si para cada subintervalo $m \in [m_0, m_1]$ de una partición de $[0, \bar{J}]$ en $96$ piezas se viola al menos una de las dos condiciones necesarias ($\mathbb{E}[i_\star] < i_{\min}$ o $\mathbb{E}[i_\star] + (P - 4T)_+ \omega_\star - 2T \omega_\star^2 < 2T$), la caja 4D queda refutada.

---

### Bloque V — Certificación Computacional Racional en las $99.075$ Hojas (`L22`–`L26`)

12. **`L24`–`L26` (Polinomios de Bernstein, intervalos centrados y cobertura exacta de $\mathcal{R}_0 \cup \mathcal{R}_1$):**
    - Para certificar rigurosamente en aritmética racional $\sup_{(d, W)\in\Omega} \{\dots\} \le \text{techo}$ sobre todo el continuo $d \in [0, d_{\max}]$ sin errores de muestreo, `L24` divide $[0, d_{\max}]$ en tres regiones (`low`: $[0, q_{\text{lo}}]$, `cross`: $[q_{\text{lo}}, q_{\text{hi}}]$, `high`: $[q_{\text{hi}}, d_{\max}]$) y dos ramas de $W$ ($W \in [0, 1/2]$ sin penalización $K d$, conteniendo la frontera cerrada $W = 1/2$, y $W \in [1/2, 1]$ con penalización $-Kd$). Como el funcional es afín en $W$ con coeficiente $A(d)$, su máximo en $W$ se alcanza en los extremos del intervalo de $W$, reduciendo cada candidato a un polinomio de grado $\le 3$ en $d$ cuyos coeficientes son intervalos racionales (o intervalos centrados de Taylor de primer orden en $(x, z, L)$ en `L25`). El máximo de un polinomio en $[d_{\text{lo}}, d_{\text{hi}}]$ queda acotado superiormente por el máximo de sus coeficientes en la base de Bernstein (no negativa y de suma $1$), refinando por bisección de $[d_{\text{lo}}, d_{\text{hi}}]$ hasta profundidad $\le 15$.
    - El certificado racional [`cobertura_momentos_02450.json`](../COTA_GLOBAL_0249/cobertura_momentos_02450.json) (SHA-256 `abec25edf3581f4887f3098cde36fd16aee854d9eb3c649bb99bd7d935f1d15f`) contiene exactamente **$198.148$ eventos** ($99.073$ bisecciones cerradas exactas + **$99.075$ hojas**: $189$ en $\mathcal{R}_0$ y $98.886$ en $\mathcal{R}_1$, distribuidas en $39.177$ hojas heredadas `L22`, $35.315$ hojas de `momentos_directos` `L15`, $4.150$ hojas de `refinamiento_previo` y $20.433$ hojas de `momentos_conjuntos` con $595.383$ subintervalos de grado) que particionan $\mathcal{R}_0 \cup \mathcal{R}_1$ con pila final vacía y suma exacta de hipervolúmenes $\frac{1}{9400} + \frac{51}{235000} = \frac{19}{58750}$. $\square$

---

## 3. Dependencias Bibliográficas Externas Explícitas

La demostración utiliza **una única entrada matemática externa no reconstruida desde axiomas elementales** (más la referencia metodológica a Razborov 2021 para la completación por independencia, cuya versión de 1 paso `L04` sí está demostrada autocontenidamente arriba desde Mantel ponderado `L03`):

1. **Balogh, J., Clemen, F. C., & Lidický, B. (2021).** *Max Cuts in Triangle-free Graphs.* `arXiv:2103.14179` (publicado en *Trends in Mathematics / Extended Abstracts EuroComb 2021*, pp. 509–514).
   - **Enunciado exacto utilizado (`Theorem 1.2(a,b)`):** Para todo grafo simple libre de triángulos $G$ de orden $n$ suficientemente grande ($n \ge n_0$):
     - **(a)** Existe una bipartición de $V(G)$ que elimina a lo sumo $\frac{1}{23.5} n^2 = \frac{2}{47} n^2$ aristas ($i(G) \le \frac{2}{47} n^2$).
     - **(b)** Si $e(G) \ge 0.3197 \binom{n}{2} = \frac{3197}{10000}\binom{n}{2}$, existe una bipartición de $V(G)$ que elimina a lo sumo $\frac{1}{25} n^2$ aristas ($i(G) \le \frac{1}{25} n^2$).
   - **Naturaleza de la prueba en BCL (2021):** Álgebras de banderas (*flag algebras*) asistidas por ordenador (SDP de cortes locales). Como se documenta en [`C22_BCL_SOURCE_ASSESSMENT.md`](../PAPER_FORMALIZACION_ERDOS128/proof_audit/C22_BCL_SOURCE_ASSESSMENT.md), los certificados racionales SDP primarios de BCL (2021) no se han regenerado en este proyecto y figuran como **hipótesis externa explícita** (`LargeOrderCutBound (2/47) n0` y `LargeOrderDenseCutBound (3197/10000) (1/25) n1` en `BCLWeightedTransfer.lean`).

2. **Razborov, A. A. (2021).** *More about sparse halves in triangle-free graphs.* `arXiv:2104.09406` (publicado en *Sbornik: Mathematics*, 213(1), 2022, 109–128).
   - **Relación con la prueba:** Fuente conceptual de la completación por independencia tras bipartización ($\beta \le 27/1024 \approx 0.026367$). En nuestra prueba de $49/2000$, el lema de completación en 1 paso `L04` ($\beta(G,w) \le \psi(\alpha(G,w))$) ha sido **reconstruido y demostrado autocontenidamente** a partir de Mantel ponderado `L03` (sin invocar el resultado de 2 pasos de Razborov como caja negra).

---

## 4. Certificados Ejecutables e Instrucciones de Verificación

Todos los comandos siguientes se ejecutan desde la raíz del repositorio (`d:\Proyectos\Mates\Erdos128`) con Python 3.12 en aritmética racional exacta `fractions.Fraction` y con aserciones activas (`python -B`, nunca `-O`):

1. **Verificador independiente autocontenido (cero imports de los módulos históricos `C0`–`C6`):**
   ```powershell
   python -B .aporithm/research/VALIDACION_NUCLEO_02450_20261121/verificador_independiente_02450.py
   ```
   - Verifica desde cero `L04`, `L06`, `L08`–`L09` (prueba analítica de dos cuadráticas + $512$ subintervalos), `L10`, `G01` (identidad finita de Gram), la partición geométrica exacta de las dos raíces por los $198.148$ eventos ($99.075$ hojas, $0$ abiertas) y una muestra estratificada completa de hojas evaluada con una **segunda implementación independiente** de las $16$ razones de hoja y los $4$ modos duales (`ordinary`, `upper_price`, `centered`, `fast`). Tiempo: $\sim 6\text{ s}$.

2. **Controles independientes adicionales del dossier de auditoría (`PAPER_FORMALIZACION_ERDOS128/reproducibility/`):**
   ```powershell
   python -B .aporithm/research/PAPER_FORMALIZACION_ERDOS128/reproducibility/independent_boundary_guards.py
   python -B .aporithm/research/PAPER_FORMALIZACION_ERDOS128/reproducibility/independent_geometry.py .aporithm/research/COTA_GLOBAL_0249/cobertura_momentos_02450.json
   python -B .aporithm/research/PAPER_FORMALIZACION_ERDOS128/reproducibility/independent_bernstein.py
   python -B .aporithm/research/PAPER_FORMALIZACION_ERDOS128/reproducibility/independent_graph_controls.py
   python -B .aporithm/research/PAPER_FORMALIZACION_ERDOS128/proof_audit/gram_factor_controls.py
   ```

3. **Verificador histórico integral de las $99.075$ hojas (`Fraction` puro, tiempo $\sim 3.74\text{ horas}$):**
   ```powershell
   python -B .aporithm/research/COTA_GLOBAL_0249/verificar_momentos_conjuntos.py .aporithm/research/COTA_GLOBAL_0249/cobertura_momentos_02450.json
   ```
   - El recibo auditado de su ejecución integral (`13.471,672 s`, `returncode = 0`, $99.075$ hojas y $595.383$ intervalos de grado validados) se conserva en [`FULL_FRACTION_RECEIPT_20261117.json`](../PAPER_FORMALIZACION_ERDOS128/proof_audit/FULL_FRACTION_RECEIPT_20261117.json).

---

## 5. Lista Explícita de Puntos que Requieren el Mayor Escrutinio Humano

Para facilitar una revisión humana adversarial y eficiente, señalamos los **seis puntos matemáticos y computacionales más delicados** de la cadena:

1. **Normalización y transferencia exacta de `BCL 1.2(a,b)` (`L05`):**
   - Comprobar en el texto primario de Balogh–Clemen–Lidický (2021) que el umbral de densidad de aristas $\frac{3197}{10000}\binom{n}{2}$ y las cotas de borrado $\frac{1}{23.5}n^2 = \frac{2}{47}n^2$ y $\frac{1}{25}n^2$ están expresados con nuestra misma convención (aristas no orientadas divididas por $n^2$, mientras que la densidad de aristas divide por $\binom{n}{2}$, de modo que $e(G)/\binom{n}{2} \sim 2 E_G(w) = \rho(G, w)$).
   - Confirmar que el paso al límite desde pesos racionales $w \in \mathbb{Q}_{>0}^{|V|}$ a reales $w \in \mathbb{R}_{>0}^{|V|}$ usa únicamente la implicación bajo la condición abierta $\rho(G, w) > R = 3197/10000$ (cuya contraposición es $i(G, w) > 1/25 \implies \rho(G, w) \le R$), sin requerir el teorema de BCL en la frontera crítica $\rho = R$.

2. **Derivación de la función de completación $\psi(a)$ en la rama baja $a \in [1/3, 3/8]$ (`L04`):**
   - Mientras que la rama $a \in [3/8, 1/2]$ ($\psi_2(a) = \frac{1}{2}a(1/2-a)$) se obtiene de forma inmediata tomando $u = 1/4$ en Mantel ponderado sobre la compra residual de masa $1/2 - a$, la rama $a \in [1/3, 3/8]$ ($\psi_1(a) = \frac{3}{2}a^2 - \frac{5}{4}a + \frac{9}{32}$) combina el perfil $w\mathbf{1}_I + g^\star$ con un perfil reescalado sobre $I' \cup \text{supp}(g^\star)$ para eliminar el peor parámetro $u \in [0, 1/4]$. Revisar la optimización minimax sobre $(t, u)$ en `MAPA_COMPLETO_DE_LA_PRUEBA.md` (`L04`, líneas 226–246).

3. **Acoplamiento del corte aleatorio de dos referencias $(b, u) \sim \pi \times \nu_d$ (`L16`):**
   - Verificar que la ley conjunta de la raíz $b \in X$ y el pivote $u \in Y$ es la **ley producto independiente** $\pi \times \nu_d$, y que la independencia de $S_b = N_Y(b)$ (por ausencia de triángulos) junto con la disjunción $N_Y(e_1) \cap N_Y(e_2) = \emptyset$ para toda arista $\{e_1, e_2\} \in E(X)$ justifican cada coeficiente ($B_X/r$, $y^2 \bar{J}$, $xyL/2$, $-xy(\mathcal{P} + Q_{\text{cross}})/4$) sin asumir independencia entre los campos $d_v$ y $W_v$.

4. **Conjugación por grado $q_v = (d_v/r)^{1/4}$, vértices aislados en $Y$ y guardas de signo en `G01`/`L18`:**
   - Revisar la aplicación del Lema Finito de Gram `G01` a $K'_{uv} = q_u q_v K_{uv}$ y $B'_{uv} = q_u^{\text{inv}} q_v^{\text{inv}} (B_Y)_{uv}$ (en [`GRAM_FACTOR_TWO.md`](../PAPER_FORMALIZACION_ERDOS128/proof_audit/GRAM_FACTOR_TWO.md) §4): comprobar que $d_u = 0 \implies (B_Y)_{uv} = 0$ conserva $\operatorname{Tr}(B' K') = \operatorname{Tr}(B_Y K)$, que la masa orientada eliminada al restringir a los pares entre $S_{b^\star}$ y $Y \setminus S_{b^\star}$ es $2m = 2 J_{b^\star}$ (dando $\|B'\|_{\text{HS}}^2 \le r(1 - 2m/d_{\max})$), y que las guardas $r > 6\bar{J}$, $d_{\max} > 2\bar{J}$ y $0 \le m \le \bar{J}$ garantizan la positividad estricta de $r - 2m - 4\bar{J} > 0$ antes de elevar al cuadrado.

5. **Tratamiento de la frontera $W = 1/2$ y división por $d h$ con numerador negativo en los duales polinómicos (`L14`, `L24`):**
   -En $W = 1/2$, el indicador $\mathbf{1}_{\{W > 1/2\}}$ de $M_2$ vale **cero**; por tanto, la rama inferior $W \in [0, 1/2]$ (sin penalización $-Kd$) **debe** incluir el punto $W = 1/2$, mientras que la rama superior $W \in [1/2, 1]$ usa la clausura continua con penalización $-Kd$ para mayorar $\sup_{W > 1/2}$.
   - Al sustituir la cota superior ($D$) multiplicando por $d h > 0$ y dividir el máximo polinómico `top` en $[d_{\text{lo}}, d_{\text{hi}}]$ por $d h$, cuando `top < 0` es obligatorio dividir por el extremo **mayor** $d_{\text{hi}} h_{\text{hi}}$ (y cuando `top >= 0`, por $d_{\text{lo}} h_{\text{lo}}$).

6. **Aritmética de intervalos centrados y modo `fast_upper` (`L25`):**
   - Revisar en [`intervalos_centrados.py`](../COTA_GLOBAL_0249/intervalos_centrados.py) (y su re-implementación independiente `IndepCentered` / `bernstein_upper_fast_centered` en [`verificador_independiente_02450.py`](verificador_independiente_02450.py)) que la regla de la cadena para gradientes intervalares $[g_x, g_z, g_L]$ sobre el rectángulo $(X, Z, L)$ y la combinación lineal con los pesos no negativos de Bernstein $w_{k,j} \ge 0$ producen una cota superior rigurosa del polinomio en todo punto de la caja 4D.
