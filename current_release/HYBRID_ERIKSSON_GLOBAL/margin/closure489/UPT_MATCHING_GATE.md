# Penalización UPT, independencia y dos bloques de un matching inducido

## Truncación de la rama bipartita de Eriksson

Sea G finito simple y sin triángulos, con pesos no negativos de suma uno. Escribimos ρ para la densidad orientada y β para la energía mínima de una mitad, cuyas aristas se cuentan una vez. Supóngase β≥b>0, ρ≤ρ̄ y que todo independiente pesa a lo sumo α<1/2. Si U es bipartito, cada orilla pesa a lo sumo α. En la rama de masa u=w(U)≥1/2 se obtiene 0≤h=2u−1≤4α−1. Si α<1/4 la rama queda vacía.

Para κ≥0, w₀=1/2−δ≥0, |δ|+κ≤1/2, λ>0, R=ρ̄−8b>0, el discriminante del rombo da la siguiente función que θ debe mayorar en dicha rama:
    f(h) = 4λh/(h+λ)² − (8λb/R)(w₀+κh)(h/(h+λ))²(1+h)/(1−h).
Se obtiene despejando θ en la cuártica del certificado regional, con multiplicador positivo R(1−h)(h+λ)². En h≥λ el primer término es decreciente y el término que se resta es no negativo y creciente. Por tanto **cuando λ≤4α−1 la mejor θ obtenible con esta cuártica permanece idéntica bajo la nueva truncación**. Si R=0 la penalización puntual ya se anula y se evita dividir por R. El caso κ<0 requeriría su propio estudio de monotonía. [Derivación original y alcance de los pesos](../../audit/AUDIT.md), [cuártica anterior](../../audit/upt.py).

Para α=93/250 y α=373/1000 los extremos son 61/125 y 123/250. Se comprobaron los dos patrones bipartitos, δ=0, κ=1/2, siete valores de λ y ambos umbrales, con precios reconstruidos en dos leyes centrales congeladas. Ninguna de las 56 comparaciones mejoró el precio a la resolución racional ensayada. Para los λ que exceden el extremo esto es un resultado de esa búsqueda finita. [Precios y hashes de entrada](upt_alpha_gate.json).

## Producto de dos márgenes de independencia

Se fijan cuatro raíces con tipo inducido 2K₂ y dos familias A,B de firmas de adyacencia. En cada familia todas las máscaras son no vacías y tienen intersección por pares. Dos vértices cuya firma pertenezca a una misma familia comparten un vecino y, por ausencia de triángulos, forman una no arista. Por tanto sus masas condicionales m_A,m_B son a lo sumo α. Para toda función real v de una firma,
    E[1_{2K₂}(α−m_A)(α−m_B) E[v | raíces]²] ≥ 0.
Las dos posiciones para las masas y las dos para el cuadrado se toman independientes frente a las cuatro raíces. No se restringen las aristas que conectan distintas posiciones libres. Los conjuntos A y B pueden solaparse.

Esta familia fue descubierta simultáneamente en el frente maestro para los siete tipos de cuatro raíces. La aportación local son 24 direcciones concretas del matching, probadas sobre dos instantáneas inmutables. En cada una de las direcciones aceptadas, los precios con un solo factor y el mismo vector son no negativos. A b=239/10000 se alcanzan −1,55784367·10⁻⁷ y −5,20610422·10⁻⁸. A 19/800 se conservan −1,51951369·10⁻⁷ y −5,13445905·10⁻⁸. Un segundo contador recorrió 9.840 coeficientes host y encontró igualdad exacta. La clave CAPPAIR4 codifica las máscaras originales, incluyendo las dos uniones y el vector entero escalado por 100.000. [Direcciones](cap_pair_directions.json), [oráculo](cap_pair_rows.py), [segundo recuento](cap_pair_replay.json).

## Un traslado de masa que usa la energía del cruce

Sean I,A,B tres conjuntos independientes disjuntos, D=V∖I, m=w(I)<1/2, x=w(A), y=w(B) y C_AB la energía sin orientar entre A y B. Aquí se permite que I sea vacío y se admiten masas cero. Sean w_D,w_A,w_B las capacidades restringidas. Póngase q=y w_A−x w_B. Su masa es cero y su energía firmada es −xy C_AB. Para cualquier γ≥0 con γx,γy≤1−2m, las capacidades (w_D±γq)/(2(1−m)) son mitades físicas. Se prueba sitio por sitio usando que A y B están en D. Al escribir F_I=e(D)−4b(1−m)² y L=⟨w_D,q⟩, se obtiene
    F_I ± γ L − γ²xy C_AB ≥ 0.
Al menos una orientación ahorra γ|L|+γ²xy C_AB respecto de la construcción que compra D proporcionalmente. El resultado tiene cuatro muestras libres para γ constante. El complemento de cada compra es también una mitad física. [Lema desde las capacidades en Lean 4.21.0](TransportEight.lean).

El tope de independencia da γ=(1−2α)/α. Si I∪A e I∪B son independientes, x,y≤α−m y ((α-m)/α≤1-2m) porque α≤1/2. Entonces se permite γ=1/α. Otra opción es γ=(1−2α)/(x+y) si x+y>0; al multiplicar por (x+y)² se obtiene un polinomio de orden ocho. Para x+y=0 ese polinomio se anula. En el caso I=∅ puede sustituirse 1−2α por 1. El desplazamiento simultáneo de los bloques opuestos del 2K₂ con signos aleatorios independientes también preserva la masa al sumar dos de estos desplazamientos con soportes disjuntos.

Se calcularon β y la energía directamente sobre C₅, C₇, Clebsch, Grötzsch, Petersen y Wagner con dos ponderaciones cada uno. En 1.734 compras se comprobaron masas exactas, capacidades, identidad cuadrática y los dos costes; 1.150 elecciones mejoraron estrictamente la compra plana del complemento. [Ensayos físicos](upt_transport_physical.json).

## Barrera precisa en las dos marginales

En cada instantánea se evaluaron **32.856 precios con aritmética entera**, distribuidos entre 1.776 simétricos, 3.552 traslados con signo, 3.552 complementarios, 3.552 normalizados por la masa y 20.424 productos triples que incluyen la compra del complemento y/o márgenes independientes. El mínimo de la lista completa fue estrictamente positivo en las dos leyes. Los recibos guardan la fracción mínima por familia. **Ninguna combinación no negativa de esos 32.856 precios puede separar esa marginal**, incluso si todos se añaden simultáneamente. Esta restricción se refiere a cada lista de precios ensayada y a sus dos marginales concretas.

También se sondeó un lápiz de matrices que acopla los dos signos del traslado con un vector de firmas. Para toda función de las raíces z y todo real t, las dos compras y los pesos (z±t)²/2 implican
    (z²+t²)F_I + 2ztγL − t²γ²xy C_AB ≥ 0.
La fórmula retiene cuatro muestras libres cuando z es una esperanza de una firma. Las pruebas sobre el subespacio positivo del precio anterior y sobre el lápiz completo no hallaron nuevas direcciones que pasasen el comparador individual; este sondeo espectral es numérico. [Barrera exacta](upt_transport_barrier.json), [ensayo espectral](upt_transport_positive_pencil.json).

El número de regiones de densidad cerradas por estos controles locales es cero. El uso de las direcciones CAPPAIR4 en una cartera universal se verifica por separado en el frente maestro.

