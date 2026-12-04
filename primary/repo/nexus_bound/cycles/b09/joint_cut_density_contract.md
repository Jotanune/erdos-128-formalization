# B09 · Presupuesto conjunto de bipartización y densidad

**Afirmación candidata.** En el núcleo denso B08, conservar el mismo corte mínimo y sus cuantificadores. Si \(i+(3/20)(P-151/1000)\le2/47\), entonces \(\beta<488899/20000000\), en particular el \(489/20000\) exigido por la obligación. \(P=E(w)\) cuenta cada arista no orientada una vez. La hipótesis \(i>411/10000\) y BCL 1.2(b) dan \(P\le3197/20000\). La rama complementaria es \(i+(3/20)(P-151/1000)>2/47\), con el mismo P, i y original. No se actualiza la cota universal por esta exclusión regional.

**Mecanismo.** En B08 el presupuesto \(i\le I=2/47\) y el techo de P se habían aplicado separadamente. Aquí se sustituye \(i\le I_c(P)=I-(3/20)(P-P_0)\), \(P_0=151/1000\), antes de eliminar j. Conservar los pisos de \(j_*(x)\) y las guardas M1–M3 del corte original. Los techos \(r_+,s_+\) y el coeficiente inferior D de la cuadrática de cuota de B08 sólo usan \(i\le I\). La tangente a contacto \(n_0\) queda común para todo P.

Sean \(J_x(j;i)=j[1-2(T-i+j)/(xk)]/y^2\), y \(C(P,i,j)/h\) el precio compensado de B08. Sustituir \(i=I_c(P)\) en ambos es seguro por monotonía en i. Después de acotar j por la tangente su techo es

    Jbar <= J_x(j_*; I_c(P)) + (C(P, I_c(P), j_*)/h)_+ n0.

La derivada de \(J_x\) decrece en j. El techo de la pendiente total en \(j_*\) es convexo en P, pues el primer término es afín y el resto es proporcional a la parte positiva de una función afín. Los dos extremos bastan para certificar que es negativo. El techo final de Jbar es también convexo en P.

Para \(A(P)=x(I_c(P)+2kP)/(2y)\), la prueba de restitución centrada conserva \(K\ge\max(0,\min(\gamma,(T-A(P))/k^2))\), \(\gamma=\mu-d_{\max}q\). Sustituir q y \(T/y^2\) por sus pisos racionales, y s por su techo, en \(H(f)=qf+(T/y^2)f/(s-f)\) da un minorante convexo creciente. Elegir una tangente fija de pendiente positiva \(\ell\) y ordenada c. Se deduce \(Jbar\ge\ell\min(\gamma_-,(T-A(P))/k^2)+c\). Este lado es cóncavo en P. La diferencia con el techo convexo anterior es cóncava, así que los recintos de Bernstein sólo comparan los dos valores extremos de P, **sin dividir en cajas la coordenada de P ni la de i**. En cada recinto de x, la misma tangente se usa para ambos extremos.

**Presupuesto y falsación.** Ocho intervalos fijos de x, dos extremos de P, Fraction sin solver y ejecución de hasta 5 s. Revisar signos de ambas tangentes, compensación de P−i, las pendientes por encima de \(j_*\), dominio de H, normalización y la unidad de energía del margen. Una evaluación exacta de 8/8 recintos preliminares da margen mayor que \(69/100000\) a \(489/20000\) y \(25/100000\) a \(488899/20000000\), ambos en unidades normalizadas de Jbar. Comparar con B08, B03 y reglas puntuales más fuertes. Guardar la prueba sólo después de falsación y auditoría independientes. El caso denso fuera del presupuesto conjunto sigue abierto.
