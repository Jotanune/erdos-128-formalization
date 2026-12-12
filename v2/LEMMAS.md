# Two auxiliary inequalities in the formal inventory

[En español](#dos-desigualdades-auxiliares) · [Axiom reports](reference/print-axioms.txt) · [Inventory](heritage/INVENTORY.md)

## A single withdrawal and the two resulting halves

The declarations [`complementary`](formal/src/Helpers/Complement.lean) and [`two_halves`](formal/src/Helpers/TwoHalves.lean) are in `L128.Helpers`. Write $E$ for the unordered quadratic cost and suppose that every physical half has cost at least $b$. Split a probability weight as $w=X+Y$ with both subweights nonnegative and $|X|=(1+d)/2$, $d\ge0$. Let $F\le X$ be a nonnegative random subweight of finite support with $|F|=d/2$ and $\mathbb E F=dX/(1+d)$. Write

$$
 x=2E(X),\quad y=2E(Y),\quad \rho=2E(w),\quad K=2(1+d)\mathbb E E(F).
$$

Both $X-F$ and $Y+F$ are halves in every outcome. Expanding their energies, taking expectations and multiplying by $2(1+d)$ gives

$$
 2b(1+d)\le (1-d)x+K,\qquad
 2b(1+d)\le y+d(\rho-x)+K.
$$

Indeed the mixed term in the first expansion is fixed by the mean of $F$. In the second one uses $2(E(w)-E(X)-E(Y))=\rho-x-y$. The argument allows $X$ and $Y$ to be positive at the same vertex.

Suppose $b>0$ and $X=A_0+A_1$ with $A_i\ge0$ and $E(A_i)=0$. Each mass $a_i=|A_i|$ is strictly less than $1/2$, since otherwise a proportional half has cost zero. Hence $d<1$ and $a_i>d/2$. Choose $F=dA_i/(2a_i)$ with probability $2a_i/(1+d)$. The prescribed mean holds and $K=0$. The two estimates yield

$$
 x\ge\frac{2b(1+d)}{1-d},\qquad
 \frac{4bd^2}{1-d}\le d(x-2b)\le y-2b+(\rho-4b)d.
$$

## The centred cyclic square

For independent draws $I,J,K$ from a finite probability law, suppose $f(i,j,k)=f(j,k,i)$ and $\mathbb E_J h(i,J)=0$ for every $i$. The [cyclic identity](formal/src/Helpers/Cyclic.lean) is obtained by expanding the expectation of the square of $f(I,J,K)-h(I,J)-h(J,K)-h(K,I)$. Products of adjacent pair functions have mean zero by conditioning. With $f=f(I,J,K)$ and $h=h(I,J)$ this proves

$$
 0\le \mathbb E f^2+3\mathbb E h^2-6\mathbb E(fh).
$$

The draws can coincide. The [eight-position version](formal/src/Helpers/Eight.lean) uses independent additional positions to express the expectations in the finite graph law problem.

## Dos desigualdades auxiliares

**Dos mitades obtenidas con una sola extracción.** Supongamos que toda mitad admisible tiene coste al menos $b$. Descompongamos el peso de probabilidad en dos subpesos $w=X+Y$ con $|X|=(1+d)/2$ y $d\ge0$. Si se retira de $X$ una masa aleatoria $F$ con un número finito de valores posibles, $0\le F\le X$, $|F|=d/2$ y $\mathbb E F=dX/(1+d)$, resultan dos mitades complementarias, $X-F$ e $Y+F$. Con la notación de la primera fórmula, al desarrollar los costes y multiplicar sus medias por $2(1+d)$ se obtienen las dos cotas siguientes a esa fórmula. En el segundo desarrollo la contribución mixta se calcula a partir de $\rho-x-y$. No se exige que los soportes de $X$ e $Y$ sean disjuntos.

Si $b>0$ y $X$ es suma de dos subpesos $A_0,A_1$ de coste cero, ninguno alcanza masa $1/2$, pues en ese caso se obtendría una mitad de coste cero por homotecia. Así $d<1$ y cada masa $a_i$ supera $d/2$. Basta tomar una fracción $d/(2a_i)$ de $A_i$ con probabilidad $2a_i/(1+d)$. Se conserva la media requerida y se anula el término $K$. Sustituyendo se obtiene la doble desigualdad para $d(x-2b)$, incluso cuando $d=0$.

**Cuadrado cíclico centrado.** Sean $I,J,K$ extracciones independientes con la misma ley finita. Si $f$ es invariante por permutación cíclica y $h$ tiene media cero en la segunda variable para cada valor de la primera, basta desarrollar el cuadrado de la diferencia entre $f$ y la suma de los tres términos de pares orientados. El valor medio de cada producto de dos términos de pares se anula al condicionar en el índice común. La simetría cíclica iguala los tres productos mixtos con $f$. Resulta la desigualdad anterior sin exigir que las extracciones sean distintas.
