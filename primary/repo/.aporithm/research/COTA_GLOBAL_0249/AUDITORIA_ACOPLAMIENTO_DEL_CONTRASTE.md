# Auditoría del acoplamiento entre el coste interno y el contraste

**Dictamen favorable a la desigualdad corregida.** Para todo grafo finito simple sin triángulos con pesos positivos normalizados y toda partición \(X,Y\) con \(x=w(X)>0,\ y=w(Y)>0,\ r>0\), la contribución conjunta de las aristas de \(X\) al presupuesto de contraste se puede acotar por
\[
\bar A+\lambda\min\{\bar A,\ a(B/2+\bar J/r)\},
\qquad \bar A=B_X/r,\quad 0\le\lambda\le1.
\]
La demostración mantiene la política de selección y las capacidades físicas del original. La existencia de una mejora del presupuesto no determina por sí sola un nuevo valor universal de \(\beta\). [Prueba del proyecto](ACOPLAMIENTO_DEL_COSTE_INTERNO_Y_EL_CONTRASTE.md) · [Identidad de contraste utilizada](DESCUENTO_POR_CONTRASTE_DEL_MISMO_CORTE.md)

## Reconstrucción independiente

Sean \(\pi_b=w_b/x\) en \(X\), \(\nu_u=w_u/y\) en \(Y\), \(d_u=\nu(N_Y(u))\), \(r=\mathbb E_\nu d\) y \(\nu_d(u)=\nu_ud_u/r\). Escribo \(S_{bu}=2{\bf1}_{bu\in E}-1\), \(h_u=\mathbb E_\pi S_{bu}\), \(B=\mathbb E_{\nu_d}|h|\) y \(t_b=\mathbb E_{\nu_d}S_{bu}h_u\). Para \(b\in X\), \(d_X(b)\) es su grado físico interno y \(J_b\) la energía en \(Y\setminus N_Y(b)\) con pesos \(\nu\). Entonces \(\bar J=\mathbb E_\pi J_b\) y \(B_X=\sum_{b\in X}w_bd_X(b)J_b\).

Escribo \(a=E_X(w)\) y \(a_u=E_{X\setminus N_X(u)}(w)\), contando cada arista una vez. La independencia de \(N_X(u)\) implica que cada arista interna de \(X\) toca a lo sumo un vecino de \(u\). Por ello \(\sum_{b\in N_X(u)}w_bd_X(b)=a-a_u\) y
\[
\sum_{b\in X}w_bd_X(b)S_{bu}=-2a_u.
\]
La misma cuenta para \(N_Y(b)\) da \(J_b=r/2-\sum_{u\in N_Y(b)}\nu_ud_u\). De las dos igualdades y del intercambio de sumas finitas se siguen \(\bar A=\mathbb E_{\nu_d}a_u\), \(\mathbb E_{\nu_d}h=-2\bar J/r\) y \((x/2)\mathbb E_\pi[d_X(b)t_b]=-\mathbb E_{\nu_d}h_ua_u\).

La identidad de la esperanza del contraste contiene \(-(x/2)\mathbb E_\pi[d_X(b)t_b]\). El presupuesto energético resta \(\lambda\) veces esa esperanza. Por consiguiente las dos contribuciones que provienen de \(X\) suman exactamente \(\bar A-\lambda\mathbb E_{\nu_d}[h_ua_u]\). A partir de \(0\le a_u\le a\), \(h_u\in[-1,1]\) y \(h_-=\max(0,-h)\),
\[
-\mathbb E_{\nu_d}h_ua_u
\le \min\{\mathbb E_{\nu_d}a_u,\ a\mathbb E_{\nu_d}h_-\}
=\min\{\bar A,\ a(B/2+\bar J/r)\}.
\]
En particular \(B/2+\bar J/r\le B\), pues \(B/2-\bar J/r=\mathbb E_{\nu_d}h_+\ge0\). La nueva cota permite elegir cualquiera de estas dos ramas en cada intervalo de \(m\). Al utilizar la cota calculada de \(\bar A\) en cualquiera de ellas se mantiene la dirección de la desigualdad.

### Monotonía

Para la segunda rama se puede sustituir \(a\) por \(a_{\rm hi}\ge a\) antes de separar coeficientes. En las cajas donde \(b\le P\le R/2\), la derivada respecto de \(i\), manteniendo fijos los observables del original y \(\bar A\), es
\[
y(M+\lambda\bar m)+x(B-\lambda H_2)+\lambda(B/2+\bar J/r)\ge0 .
\]
Aquí \(M\ge|\bar m|\) y \(0\le H_2\le B\). Para la primera rama se suprime el último sumando y la derivada sigue siendo no negativa. Así ambas permiten la comparación algebraica en el techo \(i_{\rm hi}\) con las dos guardas que ya exige la monotonía. [Auditoría de las guardas](AUDITORIA_CONTRASTE_DEL_CORTE.md)

## Falsador del signo descartado

Tómese \(C_5\) de aristas cíclicas \(01,12,23,34,40\), con pesos \(1/5\), \(X=\{0,1\}\) e \(Y=\{2,3,4\}\). Entonces \(a=1/25,\ r=4/9\), y la ley \(\nu_d\) da pesos \(1/4,1/2,1/4\) a \(2,3,4\). Sólo \(u=3\) tiene \(h_u=-1,\ a_u=a\). En los otros dos vértices \(h_u=a_u=0\). Luego
\[
B=1/2,\qquad \bar J/r=1/4,\qquad -\mathbb E_{\nu_d}h_ua_u=1/50.
\]
La expresión propuesta inicialmente \(a(B/2-\bar J/r)\) vale cero. La expresión corregida vale \(1/50\). Este corte verifica las hipótesis de la identidad formulada para particiones arbitrarias. Su coste interno es \(3/25\), mientras que un corte óptimo del pentágono tiene coste \(1/25\). El ejemplo localiza el error de signo en aquel enunciado general.

## Réplica exacta

Ejecuté el programa en una copia aislada con `fractions.Fraction`. En todos los casos comparó las cuentas de aristas con las formas por incidencias y reprodujo el registro publicado.

| Control | Cortes examinados | Mejora estricta frente a \(aB\) |
|---|---:|---:|
| \(C_5\) uniforme | 20 | 0 |
| \(C_5\) racional | 20 | 3 |
| Petersen | 7 | 0 |
| Clebsch | 7 | 1 |
| Wagner | 6 | 0 |

El programa enumera todos los cortes de \(C_5\) que satisfacen \(r>0\). En los otros controles comprueba las máscaras de su lista fija. Para el primer corte registrado en el \(C_5\) racional el ahorro es \(6/3125\). Para Clebsch el ahorro registrado es \(1/6912\). [Registro de resultados](CONTROLES_ACOPLAMIENTO_EXACTOS.json) · [Verificador](verificar_acoplamiento_algebraico.py)

| Fuente auditada | SHA-256 |
|---|---|
| Derivación corregida | `7bc4af3c0a81212c1acebf741a5853ff495ff1f074e4996431365148a49e9f81` |
| Programa de regresión | `b04b1000663b034845768b0324812df3a02c51888d08ab7c3317342b608e276f` |
| Resultados | `8a99f481233eba8a99f894d7950c250137b0b5deafc81695f89081f3447fbb97` |

```powershell
python -B verificar_acoplamiento_algebraico.py
```

## Verificación de una banda continua mediante sus extremos

**Favorable a la compresión convexa de la caja examinada.** Para una ley física fija, se mantienen constantes \(\bar J\), los demás momentos, la rama escogida para las aristas de \(X\) y la tangente \(v\ge0\) en cada banda de \(m\). La contribución de pureza es el máximo de dos cocientes \((a+bm)/(r_{\rm hi}(1-2m/d_{\max,\rm hi}))\) sobre un denominador positivo. El signo de la segunda derivada es el de \(b+2a/d_{\max,\rm hi}\). Al multiplicar por \(d_{\max,\rm hi}/2\) se obtiene \(4(xy)_{\rm hi}v\bar J+qv(d_{\max,\rm hi}-r_{\rm lo}+v/2)\), donde \(q\) vale uno de los dos extremos de \(xy\). Ambas contribuciones son no negativas bajo la guarda explícita \(d_{\max,\rm hi}\ge r_{\rm lo}\). El término de \(B_X/r\) es afín en \(m\). Las ramas `hminus` y `Bx` añaden solamente términos afines o constantes.

El límite previo al truncamiento del sesgo es convexo en \(m\). El programa exige que en los dos extremos valga a lo sumo uno y que sean compatibles con la media. Esas dos condiciones se conservan en la banda por convexidad y por la monotonía decreciente del techo de la media. Así pueden verificarse únicamente los extremos, con la misma rama, la misma \(v\) y el mismo original. Cada cota dual en los extremos debe ser válida sobre el dominio de sitios completo. [Demostración de convexidad](CONVEXIDAD_EN_EL_MINIMO_RESIDUAL.md)

El certificado para \(T=489/20000\), el intervalo total de costes \([1/25,2/47]\) y radios \(10^{-7}\) en las otras tres coordenadas pasó la réplica aislada en `Fraction`. Usa cuatro bandas contiguas, ocho extremos y 793 tramos de grado, además de los 11 tramos que justifican el techo de \(\bar J\). El margen energético es \(10^{-6}\). La verificación anterior de esta misma caja empleaba 9934 tramos de energía. Comprobé también 112 interpolaciones interiores racionales con las dos ramas y \(\bar J\in\{0,J_{\rm top}\}\), seis mutaciones de formato y tres rechazos de guardas en pruebas de despacho. [Certificado](ACOPLAMIENTO_CONVEXO_02445_BANDA.json) · [Lector](verificar_contraste_acoplado.py)

| Elemento | SHA-256 |
|---|---|
| Prueba de convexidad | `e251b8b0d0f5f5007c92c2848e1ba1641d1797cb35b0539390cb1104576a5cac` |
| Lector de bandas | `3fd4c35cf7712265d039a6718a86a84bdf6af97252d8ff15e12006da42ace978` |
| Certificado de cuatro bandas | `ee111354b5cd39967191fde75df07be13a0d737515ca95f4d0d35f6b1762e316` |

```powershell
python -B verificar_contraste_acoplado.py ACOPLAMIENTO_CONVEXO_02445_BANDA.json
```

## Recepción del lector ampliado y controles a \(611/25000\)

El lector ampliado con SHA-256 `588d340121155975dc5950240940ab7157e96f707acf7ee2cf100c5dda4e97ce` exige catorce versiones de archivo identificadas por SHA-256. Las comprueba al comienzo y al final, verifica el umbral solicitado y conserva las raíces y divisiones del lector anterior. Reproduje una hoja acoplada en su caja de prueba y comprobé los rechazos de esa misma hoja al presentarla como bosque universal, de una huella distinta, de un manifiesto incompleto, de otro umbral y de un bosque abierto. La restauración del lector anterior se comprobó tras las ejecuciones aceptadas y rechazadas. Se utiliza un proceso independiente del generador. [Lector ampliado](verificar_cobertura_contraste_acoplado.py)

En la transición a esta versión cotejé literalmente los primeros 21000 eventos de \(T=489/20000\) y todos los campos de los dos archivos salvo la ampliación del manifiesto de doce a catorce módulos. Las 18 cajas pendientes con profundidad e índice de origen y los 70 campos históricos permanecían idénticos. El archivo anterior tiene huella `e4217f4ed19ff1a799d055346737e7600f163602b24ce804e932faade0168290` y el inicial ampliado `f868581a890fe6089806f51b08bd1b5a8c9dc49c499310a40152417fae4e0a2b`. El evento 21019 fue la primera hoja verificada con cuatro bandas convexas en ese árbol. Estos datos acreditan el prefijo de la cobertura. [Acta de migración](MIGRACION_A_COBERTURA_CONVEXA_02445.json)

También reproduje los seis controles escalares de \(T=611/25000=0{,}02444\). Cuatro utilizaron los siguientes certificados, con margen \(10^{-6}\) en cada caso.

| Control | Extremos | Tramos energéticos | Tramos del techo de \(\bar J\) |
|---|---:|---:|---:|
| [0](ACOPLAMIENTO_CONVEXO_02444_0.json) | 8 | 1876 | 18 |
| [1](ACOPLAMIENTO_CONVEXO_02444_1.json) | 16 | 4275 | 20 |
| [2](ACOPLAMIENTO_CONVEXO_02444_2.json) | 8 | 817 | 20 |
| [3](ACOPLAMIENTO_CONVEXO_02444_3.json) | 8 | 1081 | 18 |

En los otros dos controles `old.sign` devolvió `minimo_comun` y `mitad_raiz_por_grado`. La réplica verifica exactamente esas seis geometrías. [Manifiesto de los controles](PREVUELO_ACOPLADO_02444_PROPUESTA.json)

## Comparación con el techo físico de energía

**Favorable bajo las guardas de la rama.** Para \(\beta\ge T\), \(T>3/125\), la exclusión ya establecida de \(i\le1/25\) y BCL 2(b) dan \(P=i+xyL\le C=3197/20000\) en el mismo corte mínimo. Sean \(K=xyL\), \(i\le i_{\rm hi}\), \(b\le P\) y \(i_*=\min\{i_{\rm hi},C-K\}\). Se tiene \(i\le i_*\le i_{\rm hi}\), y a lo largo de \([i,i_*]\) se conserva \(b\le t+K\le C\). La monotonía demostrada permite evaluar en \(i_*\) el presupuesto entero de las dos ramas. Se acota \(B_X\) después, con \(a_*=i_*-j\). Los momentos conservan la garantía de precio asociada a \(i_{\rm hi}\). [Demostración y dependencias](COMPARACION_CON_EL_TECHO_FISICO_DEL_COSTE.md)

Las dos apariciones de \(i\) en el lector de energía corresponden a \(i_*+K=\min(i_{\rm hi}+K,C)\) e \(i_*-j\). Al variar los parámetros dentro de la caja, una variable \(K\) satisface \(K_{\rm lo}\le K\le K_{\rm hi}\). Por monotonía de la función mínimo, \(P_*\) pertenece a \([\min(i_{\rm hi}+K_{\rm lo},C),\min(i_{\rm hi}+K_{\rm hi},C)]\), y \(a_*\le\min(i_{\rm hi},C-K_{\rm lo})-j_{\rm lo}\). Esta verificación utiliza la forma exacta de las dos expresiones que consumen el coste en el módulo congelado. Las comprobaciones de los extremos de los intervalos en el código sirven además como pruebas de regresión.

La primera versión del lector admitía una cabecera interna `T=1/50` para una desigualdad realmente verificada a \(489/20000\). Reproduje el fallo, y en la versión corregida verifiqué el rechazo tanto de ese cambio como de la omisión de `T`. En pruebas adicionales se rechazaron la marca física de tipo entero, una etiqueta ajena y operaciones sobre el coste en formas distintas de las previstas. El lector corregido tiene SHA-256 `6ae505811d2bdbdbf4f04641fee325a74de402f9f9a4ad0c6fe05e457b3ccbd2`. [Lector de la comparación](verificar_contraste_con_coste_fisico.py)

El certificado de SHA-256 `f852a74580a015910ccf200442aea24f43d2975045eb46c119f64df87712a728` amplía la primera hoja convexa real del árbol a la banda completa \(1/25\le i\le2/47\). El lector anterior sólo la acreditaba en \(6397/150400\le i\le2/47\). La réplica obtuvo cuatro bandas, ocho extremos, 481 tramos de energía, 11 tramos de \(\bar J\) y margen \(10^{-6}\). Verifiqué además las inclusiones de los intervalos en 72 cuádruplas racionales de parámetros que cumplen \(P\le C\), de las que 18 activan el techo. La realizabilidad gráfica de esas cuádruplas no se usa en la demostración. [Certificado de la banda completa](COSTE_FISICO_BANDA_COMPLETA_02445.json)

El lector universal de 16 módulos tiene SHA-256 `d0da8e013d06cddd9f7ca9336c92085fc589f793f6b80089e6baff8dcd9c105d`. Reproduje en un proceso limpio el despacho de dos hojas locales, una física y otra convexa anterior, con un total de 1274 tramos de energía y 22 de \(\bar J\). Verifiqué también el rechazo de una huella omitida, un umbral de campo adulterado, una etiqueta ajena y esas dos hojas presentadas como cobertura de las raíces universales. [Lector del bosque con coste físico](verificar_cobertura_contraste_fisico.py)
