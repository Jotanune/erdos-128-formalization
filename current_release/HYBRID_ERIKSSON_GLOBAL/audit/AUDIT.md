# Auditoría matemática de las dos entregas de Lluis Eriksson

Las dos revisiones reproducen sus funcionales racionales publicados. La cota externa más fuerte es $31/1250$. Encontramos una contracción adicional para la partición bipartita que usa las mismas nueve coordenadas. Dos columnas escalares del $2K_2$ coinciden exactamente tras promediar las raíces. El nuevo lema permite investigar $489/20000$. La auditoría por sí sola no certifica este umbral.

## Fuentes, versiones y reproducción

Primera entrega de Lluis Eriksson, *Breaking the Clebsch Barrier*, v1.0.2, d13f1f25713df7509a71b565e3f5d40d3847714b. La publicación y el repositorio distinguen la parte analítica y el recuento finito. [Manuscrito primario](https://airr.science/papers/ARR-2026-23V2TB4BYA9GZBG2/) · [Revisión fijada](https://github.com/lluiseriksson/erdos-128-sparse-halves/tree/d13f1f25713df7509a71b565e3f5d40d3847714b) · [MIT](../sources/first/LICENSE)

Segunda entrega de Lluis Eriksson, *Erdős Problem #128 Below 1/40*, v1.0.1, b4e09ef25b7f0998e0ae1c01c39f795f07902fdb. En la consulta del 4 de diciembre de 2026 ambas ramas principales coincidían con las revisiones fijadas. La segunda tiene manuscrito TeX en el repositorio. El índice AIRR consultado identifica la v1 del primer trabajo. La consulta no acredita exhaustividad bibliográfica. [Segunda revisión](https://github.com/lluiseriksson/erdos128-matching-intersection/tree/b4e09ef25b7f0998e0ae1c01c39f795f07902fdb) · [Manuscrito](../sources/second/paper/erdos128_matching_intersection.tex) · [MIT](../sources/second/LICENSE) · [Índice del autor](https://airr.science/authors/lluis-eriksson/)

| Verificador original | Tiempo | Resultado observado |
|---|---:|---|
| Primer proyecto, zero-float | 17,422 s | 107/107 y 410/410 negativos. Márgenes $111141502497043/137500000000000000$ y $191457020617963/315000000000000000$ en $259/10000$ y $251/10000$ |
| Primer proyecto, cross | 32,672 s | Atlas, VF2 y reconstrucción del funcional en 15 grafos a orden 7 y 41 a orden 8. Ejercita 18/18 y 48/48 tipos SOS. La unión de soportes a orden 8 cubre 190/410 |
| Segundo proyecto, zero-float | 15,750 s | 410/410 negativos a $31/1250$, peor tipo 409, máximo aproximadamente −0,000281441058. 48 bloques ordinarios, 1.690 cuadrados más 185 enraizados |
| Segundo proyecto, cross | 44,250 s | Atlas y VF2, signos de doce familias en tres grafos físicos a sus respectivos valores verdaderos de β, identidad exacta directa en C₅ y el asimétrico de siete vértices |

El primer verificador reconstruye coeficientes del JSON, impone signos en los multiplicadores, forma matrices $V^t V$ enteras y comprueba todos los tipos. Los tests directos de grafones contrastan promedios en instancias concretas. La implicación universal requiere además que las filas representen operaciones físicas, que sus multiplicadores enraizados sean admisibles y que el muestreo reproduzca esa expansión. Las versiones de Lean declaradas en las fuentes son 4.31.0 y 4.36.0. Para los dos módulos nuevos usamos Lean 4.21.0 del proyecto. [Ejecuciones, hashes de entradas y logs](original_runs.json) · [Máximo exacto del segundo funcional](coefficient_probe.json)

## Hipótesis y construcción física de las particiones

Sea un grafo simple libre de triángulos, finito, con pesos no negativos de suma uno. Para un perfil $f$ entre cero y uno, escribimos $r_f=\sum_{v,z}w_vw_z A_{vz}f_v f_z$. La energía de una mitad vale $r_f/2$, con $\sum w_v f_v=1/2$. Su mínimo es β y $\rho=r_1$ cuenta aristas en ambas orientaciones. Bajo β≥b>0 se sigue $\rho≥8b$ tomando $f=1/2$. Todo independiente tiene masa estrictamente menor que 1/2.

**UPT y diamante.** Sea $p_v\in[0,1]$, $u=\sum w_v p_v$, $s=1-2u$, $r_U=r_p,r_D=r_{1-p}$, $M=\rho-8b$. Si $s≥0$, los perfiles $(1-p)/(1+s)$ y $(s+p)/(1+s)$ tienen masa 1/2. Al desarrollar sus energías, el primero da $r_D≥2b(1+s)^2$. La media de ambas desigualdades con pesos $s/(1+s)$ y $1/(1+s)$ da $r_U+s\rho≥2b(1+s)^2$. Para $s<0$, intercambiar $p,1-p$ y usar $h=-s$ da $r_U≥2b(1+h)^2, r_D+h\rho≥2b(1+h)^2$.

Sean $|δ|+|κ|≤1/2, w_0=1/2-δ$. En cada rama, los pesos de mezcla $1-w_0+κs$ y $w_0+κh$, respectivamente, pertenecen a [0,1]. Con
$$
 C=(1-w_0)r_D+w_0r_U+κs(r_D-r_U)-κs^2\rho-δs\rho-2b(1+s^2)
$$
se obtiene $C+M|s|/2≥0$. El primer UPT es el caso binario $δ=0,0≤κ≤1/2$. Para λ>0, la mayorante cuadrática tiene exceso $(|s|-λ)^2/(2λ)$. La mayorante cuártica del manuscrito tiene, tras multiplicar por $2t(1+t)^2$, residuo $(z-t)^2(1-z)(z+1+2t)$ para $z=|s|≤1,t>0$. Esto explica sus signos y el coste de orden ocho para dos raíces y seis muestras auxiliares. [Partición original](../sources/first/Erdos128/HalfBounds.lean) · [Generalización y envolvente](../sources/second/paper/erdos128_matching_intersection.tex)

**Dos raíces no adyacentes.** Tómese $A=N(v_1), B=N(v_2)\setminus A$, con masas $a,c$, y $D$ el resto de masa $z=1-a-c>0$. Ambos conjuntos son independientes. Se compran $A$ entero con $g_1=(1/2-a)/z$ de $D$, y $B$ entero con $g_2=(1/2-c)/z$ de $D$. Son mitades legales y $g_1+g_2=1$. Sus energías dirigidas, promediadas con pesos $g_2,g_1$, suman $g_1g_2(\rho-r_U)$, donde $U=A∪B$. Se deducen $2bz^2≤(1/2-a)(1/2-c)(\rho-r_U)$ y $8b≤\rho-r_U$. Las mismas fórmulas incluyen raíces coincidentes en un grafón escalonado, cuando $B$ está vacío.

**Matching inducido.** Cada vértice toca a lo sumo un extremo de cada arista por ausencia de triángulos. En la intersección $U$ sólo se permiten aristas entre $U_{01},U_{32}$ y entre $U_{02},U_{31}$. Cada bloque admite componentes vacías o desconectadas. Las dos particiones ortogonales se obtienen leyendo la primera o la segunda firma. Para cada partición se aplica la compra anterior. Localmente las energías y masas de los dos cortes pueden diferir. Globalmente, permutar las dos aristas es una biyección entre las inyecciones ordenadas de sus cuatro raíces y lleva una fila a la otra. Así, con multiplicador escalar constante, las dos columnas sin etiquetas coinciden tipo por tipo. Un multiplicador dependiente de la firma o una política que elija la mejor compra antes de integrar puede conservar información adicional.

La auditoría independiente recorre $8!$ inyecciones por cada tipo de orden ocho. El integrando es la indicatriz de las raíces multiplicada por la suma de dos términos. El primero es $A_{yz}(1-U_yU_z)(1/2-A_t)(1/2-B_r)$. El segundo es $-2b(1-U_t)(1-U_r)$. Al sumar una y tres unidades a los multiplicadores del certificado y dividir por el cuadrado de la escala, el cambio del funcional publicado coincide exactamente con el calculado directamente en 410/410 coordenadas. 306 coordenadas de la fila son no nulas y la diferencia entre las dos orientaciones vale cero en las 410. [Recuento independiente](coefficient_probe.py) · [Recibo](coefficient_probe.json)

**SOS y ley finita.** Condicionadas las posiciones raíz, dos grupos disjuntos de extensiones iid son independientes en el grafo físico. Si $v$ es el vector de probabilidades de flags en esa raíz, $v^t V^t V v≥0$. Puede multiplicarse por una desigualdad física válida para esa misma raíz. Promediar las raíces y agregar por tipo produce las columnas. La inyección uniforme en las posiciones de un tipo de ocho muestras cuenta los patrones de orden menor con las normalizaciones de des-etiquetado. En el grafo original los sitios se muestrean con reemplazo y varios índices pueden caer sobre la misma clase. Los argumentos admiten las coincidencias que respetan la etiqueta. No basta identificar $d^*_8$ con una lista positiva de tipos para representar un grafo físico.

**Transferencia.** Para pesos reales, usar celdas de longitudes $w_v$ y adyacencias constantes en el grafón escalonado. El promedio de cualquier perfil en cada celda conserva exactamente masa y energía, incluso con masas nulas tras suprimirlas. Para grafos uniformes, en el blow-up equilibrado levantar o promediar por fibra conserva la energía. La restricción de la energía a una transferencia $+t,-t$ entre dos coordenadas parciales es cóncava, con coeficiente cuadrático $-A_{ij}$ en unidades de masa. Algún extremo cuesta a lo sumo lo mismo. Iterando, la mitad tiene a lo sumo una coordenada parcial. Para $n$ par el subconjunto es entero y para $n$ impar se descarta la última mitad de un vértice a coste no creciente. Para capacidades desiguales la salida natural es una mitad física ponderada. [Transferencia, blow-up y pipage](../sources/first/Erdos128/BlowupAndPipage.lean) · [Alcance del módulo Lean del segundo proyecto](../sources/second/Erdos128Matching.lean)

## Contracción regional y mejora del factor de Eriksson

Supóngase que $U$ es la indicatriz de la unión disjunta de dos conjuntos independientes, $κ≥0$, $b>0$, $\rho≤\bar\rho$ garantizada para **cada grafo** del dominio. Si $u≥1/2$, comprando un lado entero y la proporción necesaria del otro se obtiene $2ub≤(1-u)r_U$, al sumar ambas compras. Para $h=2u-1$ esto significa $(1-h)r_U≥2b(1+h)$. Aquí $h<1$, pues $u=1$ forzaría un lado independiente de masa al menos 1/2. La ganancia frente al UPT ordinario en la desigualdad de $r_U$ es
$$
 2b h^2(1+h)/(1-h).
$$
Con su peso completo $w_0+κh$, la desigualdad combinada es
$$
 (1-h)(C+Mh/2)≥2b(w_0+κh)h^2(1+h).
$$

El argumento de discriminantes retiene sólo $2bw_0 h^2$ como ganancia en el UPT. Para $R=\bar\rho-8b>0$, λ>0, $0≤M≤R$, la elección $t=R/(R+2w_0 bλ)$ hace no positivo el discriminante del polinomio $Ms+tM(s-λ)^2/(4λ)+2bw_0s^2$, que es $M[(1-t)M-2bw_0tλ]$. El coeficiente cuadrático es no negativo. Si se anula, $M=w_0=0$ y el polinomio es cero. El denominador de $t$ es positivo para $R>0$. Si $R=0$ la penalización desaparece, y se puede tomar $t=1$. Si $w_0=0$ el diamante obliga $κ=0$, y $t=1$ es admisible. Un tope $\bar\rho<8b$ ya excluye β≥b por la mitad uniforme. El caso sin tope regional usa Mantel con normalización dirigida $\bar\rho=1/2$.

**Lema de contracción con el término cúbico conservado.** Con las hipótesis anteriores, basta que $0≤t≤1$ y que para $0≤h≤1$
$$
 P_R(h)=tR(h+λ)^2(1-h)-4λRh(1-h)+8λb(w_0+κh)h^2(1+h)≥0 .
$$
Entonces $C+\frac M2[s+\frac{t}{2λ}(s-λ)^2]≥0$ en ambas ramas. Para $R>0$, $P_M$ es una combinación convexa de $P_R$ y su último sumando, con pesos $M/R,1-M/R$. En la rama negativa se suma $P_M$ a $4λ$ veces la desigualdad combinada anterior y se divide por $4λ(1-h)>0$. En la positiva basta sumar al UPT ordinario el cuadrado con coeficiente $Mt/(4λ)$. El resultado usa los mismos nueve momentos. Con $a_0=tλ/2, a_1=1-t, a_2=t/(2λ)$, los coeficientes son

$$
 (w_0,1-w_0,a_0/2,-4ba_0-2b,-4ba_1,-4ba_2-2b,κ,-κ+a_2/2,-δ+a_1/2)
$$

contra $(r_U,r_D,\rho,1,s,s^2,s(r_D-r_U),s^2\rho,s\rho)$. La comprobación de $P_R$ es un problema escalar con parámetros fijos. Sus potencias de $h$ no introducen muestras en la fila que se incorpora al SDP. Una fila manteniendo este factor requiere un $U$ binario bipartito. Un perfil fraccional arbitrario conserva el UPT ordinario.

**Instancia exacta.** Con $b=489/20000, \bar\rho=3197/10000, δ=0, κ=1/8, λ=1/4$, la elección histórica regional da $9928/10417$ y el nuevo valor válido es $39532055/42668032 < 9928/10417$. La diferencia entre los lados derechos de las dos filas para un mismo grafo es $M(t_{\mathrm{hist}}-t_{\mathrm{nuevo}})(s-λ)^2/(4λ)$, positiva si $M>0, s\ne λ$. Diez intervalos racionales de Bernstein cubren [0,1]. En cada uno Lean comprueba que la expansión con coeficientes no negativos es idéntica al polinomio real. El generador y el verificador de Lean son independientes a este efecto. Esta instancia tiene como hipótesis $\rho≤3197/10000$. [Buscador racional](upt.py) · [Certificado explícito](regional_example.json) · [Lemas reales en Lean 4.21](RegionalUP.lean) · [Instancia en Lean](RegionalExample.lean) · [Log general](lean_log.txt) · [Log numérico exacto](example_lean_log.txt)

## Tests físicos, procedencia y obligaciones abiertas

La verificación independiente enumera las mitades con a lo sumo un sitio parcial para calcular β de cada grafo ponderado. Prueba C₅, Petersen, Clebsch, Wagner, Grötzsch y C₇ bajo pesos uniformes y dos familias de pesos desiguales. De 18 instancias, 14 cumplen β>0. Para éstas se usa $b=β$. Las otras cuatro se registran como degeneradas. Para todos los perfiles binarios seleccionados a partir de uniones de dos vecindades e intersecciones de un matching se comprueban las nueve coordenadas, la contracción y ambas ramas cuando se alcanzan. Resultado total de 5.760 filas exactas, 518 perfiles UPT fraccionales y residuo cero en las identidades de coeficientes. El cálculo independiente de mínimos también certifica β(Clebsch uniforme)=1/64 y que las 480 cuádruplas ordenadas tienen la propiedad de las cuatro aristas. [Código](physical_gate.py) · [Resultados por grafo y por peso](physical_gate.json)

En el proyecto local, el ciclo 059 paga $Q/\rho≤1/4000$ bajo su marca regional y ventana de densidad. El 060 da una salida del lado denso del antivecindario y el 086 mejora esa ventana a $Q/\rho≥7752/100000$. Son conclusiones referidas al mismo matching muestreado, con origen, normalización e hipótesis regionales concretas. La banda intermedia permanece disponible para desigualdades nuevas sobre las firmas del matching. Sumar probabilidades de sucesos independientes sin conservar su marca no justifica una salida en esa banda. [C059](../../nexus_region4/cycle_059/proof.md) · [C060](../../nexus_region4/cycle_060/proof.md) · [C086](../../nexus_region4/cycle_086/proof.md)

La exploración numérica de saturación de Eriksson usa reglas booleanas canónicas, cuatro pares de parámetros, nueve valores de λ y quince reinicios L-BFGS-B. La réplica local del script original dio 0,024758 para ambos mínimos en 11,8 s. [Salida original](saturation_original.log) Minimiza sobre una distribución formal flotante que se conserva en el repositorio. El suelo publicado de aproximadamente 0,024758 es experimental. La igualdad de columnas explica una repetición dentro de ese catálogo, sin limitar las compras enraizadas o las construcciones de los otros frentes del proyecto. [Código de exploración](../sources/second/solver/saturation_scan_n8.py) · [Distribución adversaria](../sources/second/certificates/d_star_n8_tight.json)

La universalidad a $489/20000$ requiere todavía un certificado global o cobertura exhaustiva de la frontera aplicable. La novedad demostrada en este informe es relativa a las dos revisiones auditadas y sus fórmulas explícitas. El certificado combinado completo de Eriksson usa pruebas de papel y Python además de Lean. Los módulos nuevos certifican el paso algebraico desde las desigualdades físicas y el valor de los parámetros. Los fuentes originales de Eriksson conservan íntegras sus licencias MIT, con copyright © 2026 Lluis Eriksson. 


Un verificador separado comprueba la identidad de grado cuatro en cinco puntos por cada intervalo, la cobertura de [0,1] y los hashes del archivo. Se ejecuta con Python estándar. [Verificador](verify_receipt.py) · [Recibo](AUDIT_RECEIPT.json)
