# Auditoría de las dos contracciones globales activas

El certificado híbrido tiene umbral $b=24773/1000000$. Las dos sustituciones de UPT usan cap de densidad dirigida $1/2$ (Mantel), $\delta=0$, $\kappa=1/2$, $w_0=1/2$. En ambas $R=1/2-8b=37727/125000>0$. Bajo la hipótesis de contradicción $\beta\ge b$, la mitad uniforme garantiza $\rho\ge 8b$. Cada conjunto independiente tiene masa menor que $1/2$, pues en caso contrario se compra dentro de él una mitad independiente. Esto verifica las condiciones de la compra bipartita.

| Regla y extensión multiplicadora activa | $\lambda$ | $\theta$ certificado | Intervalos de Bernstein |
|---|---:|---:|---:|
| Dos raíces no adyacentes, extensión lineal de índice 6 | $1/12$ | $1480747023/1493633024$ | 10 |
| Raíz $K_2+K_1$, regla de unión de índice 0, extensión lineal de índice 3 | $1/10$ | $2054801055/2077308928$ | 11 |

**H6.** La semilla es un par ordenado sin arista, con firmas $0,1,2,3$. Se seleccionan $1,2,3$, exactamente $U=N(r_0)\cup N(r_1)$. Un multiplicador entero positivo está asociado al índice 6, los demás son cero.

**H3.** La semilla de tres sitios tiene única arista $r_1r_2$. La ausencia de triángulos impide tocar ambos extremos de esa arista. Por tanto las firmas realizables son $0,1,2,3,4,5$, con los bits numerados desde cero. La regla publicada selecciona $1,2,3,5$, que equivale a tocar $r_0$ o $r_1$. La única entrada positiva del vector multiplicador es la de índice 3.

En ambos casos se usa la partición disjunta $N(r_0)$ y $N(r_1)\setminus N(r_0)$. Las dos clases son independientes por la ausencia de triángulos. La partición admite pesos arbitrarios, clases vacías y cualquier coincidencia entre raíces que respete su semilla. Los multiplicadores son densidades no negativas de extensiones de la misma raíz. [Firmas y multiplicadores extraídos directamente del JSON](global24773_active.json) · [Lema formal para la partición](Global24773Scope.lean)

El esquema de la entrada sólo difiere del certificado publicado en el campo descriptivo. Las únicas llamadas modificadas son las evaluaciones UPT cuyo término contiene un parámetro explícito de contracción. Sólo H6 y H3 lo contienen. Los términos UPT restantes se despachan al cálculo original, las listas de reglas de 3 y 4 raíces son idénticas a las publicadas y el comprobador de columnas conserva la no negatividad de los multiplicadores. En particular, el término de cuatro raíces activo usa la regla original de índice 3 con $\theta$ ordinario. Las dos vises escalares del matching tienen multiplicador cero. El código de evaluación no incorpora cajas, varianza de grado, máximo corte, grado mínimo ni la ventana regional de densidad. [Verificador híbrido](../global/verify_hybrid.py) · [Certificado definitivo](../global/cert_hybrid_24773_1000000.json)

Los módulos de H6 y H3 demuestran $P_R(h)\ge0$ para todo $h\in[0,1]$. Lean comprueba en cada subintervalo la identidad polinómica exacta y el signo de su descomposición Bernstein. El módulo de ámbito conecta cada prueba de signo con la rama difícil del lema general de partición, bajo la desigualdad física obtenida de las dos mitades. La rama de desequilibrio positivo aplica directamente el lema general. El verificador independiente por interpolación evalúa cinco puntos racionales por subintervalo, 105 puntos en total, y comprueba la cobertura y los parámetros del certificado. El recuento finito de 410 columnas sigue a cargo del verificador global. [H6 en Lean](Global24773H6.lean) · [H3 en Lean](Global24773H3.lean) · [Lema general y ambas ramas](RegionalUP.lean) · [Comprobación de firmas, columnas activas y polinomios](global24773_verify.py) · [Recibo](global24773_receipt.json)

