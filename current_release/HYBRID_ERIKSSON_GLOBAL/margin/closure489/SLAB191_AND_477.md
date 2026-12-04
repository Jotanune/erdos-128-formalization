# Integridad física de 191/8000 y prueba de un anticorte para 477/20000

Se comprobaron los 72 ficheros, 55 dependencias y 9.840 precios archivados en los 24 pares de productor y segundo verificador del manifiesto b34ab152a438f46bcc7395b81305c63c1663e6e838197ae0d1428d2e9930f60e. Los máximos son estrictamente negativos. La primera banda empieza en 19/100, por debajo de 8·191/8000=191/1000; la última termina en 1/2. Los extremos de cada par consecutivo coinciden como fracciones. Como ρ/8 es el coste de la mitad w/2 y ρ≤1/2 por Mantel ponderado, la cobertura alcanza todo contraejemplo con β≥191/8000. El pase comparó los 410 precios completos de cada par archivado y sus hashes. Para las cuotas y las cuatro implicaciones de piso que cambian de dominio se hicieron los cálculos adicionales descritos abajo. [Cadena por banda](slab191_chain.json)

## Premisas del coste mínimo

Para el grafo físico supuesto, la prueba de corte barato produce un piso válido para **cualquier bipartición**. Los teoremas uniformes a 19/800, 477/20000 y 191/8000 sólo necesitan finitud, pesos y ausencia de triángulos. La prueba toma, cuando lo requiere, un corte de mínimo coste entre las biparticiones para esos mismos pesos. Toda fila que usa la premisa de corte se aplica a los mismos pesos, aun si el corte particular se elige aleatoriamente a partir de raíces. La implicación desde β≥191/8000 a los umbrales utilizados es válida en la dirección 19/800 < 477/20000 < 191/8000. [Piso a 191/8000](../../c2_marked/FloorPrice191D8000.lean), [piso a 477/20000](../../c2_marked/FloorPrice477D20000.lean)

| Dominio físico | Deducción usada desde β≥191/8000 | Piso requerido por la cartera |
|---|---|---|
| Cualquier densidad | El piso uniforme es 396873/10000000. También cubre los pisos más débiles de 19/800 y 477/20000. | 3, 3 y 9 carteras con los tres pisos uniformes |
| 7/25≤ρ≤151/500 | A 191/8000 se excluye i≤399/10000. A 477/20000 se excluye 3987/100000≤i≤799/20000. Los dos intervalos de i se solapan. | 1997/50000, en 4 carteras |
| 151/500≤ρ≤49019/160000 | A 191/8000 se excluye i≤199/5000. A 477/20000 se excluye 7949/200000≤i≤1997/50000. Se respeta el extremo de densidad del segundo recibo. | 7963/200000, en 2 carteras |
| 49019/160000≤ρ≤3197/10000 | La base oriental se aplica en todo [151/500,8/25]. | 199/5000, en 3 carteras |

Se reprodujo de forma aislada el segundo evaluador racional en cada uno de los cuatro dominios, incluidos los controles previos del signo de σ. Los conteos de rectángulos con contradicción estricta fueron 723 (base oriental), 707 (base occidental), 160 (refuerzo occidental v4) y 1.021 (refuerzo oriental v5). Los límites de densidad y de costes son cerrados en todos los descartes. [Base oriental](slab191_floor_0.json), [base occidental](slab191_floor_1.json), [v4](slab191_floor_2.json), [v5](slab191_floor_3.json)

## BCL y las cuotas

Las ocho filas cut_R aplican BCL 1.2(a) al residual de una arista, con normalización por su masa y caso de masa cero. Se promedian las dos orientaciones posibles contra las vecindades independientes de sus extremos. De esta manera el coste mínimo i del grafo original se compara con el coste de un corte físico. El residual puede tener otra densidad que el grafo original. Las cláusulas de BCL para las colas se aplican sólo cuando el objeto normalizado satisface la hipótesis de densidad de la cláusula correspondiente. Ninguna de estas filas presupone estabilidad, grado mínimo sobre pesos maximizadores o regularidad. En particular, el rango completo de densidades se cubre en esta entrega mediante los certificados y Mantel. [Orientación física del residual](ResidueOrient.lean), [transferencia ponderada](PrintedBCL.lean)

Las 398 familias activas HC contadas con multiplicidad tienen ℓ>0 y riesgo hi/2−4b≥0. Las 433 RC4 y 55 FRC4 localizan el precio de esa compra por el cuadrado de una media condicionada o usan directamente el piso de corte. Las cuotas fraccionarias corresponden a gemelos y su redondeo de coste de corte usa ausencia de lazos. Se verificaron 55 reglas CUB y 23 FCUB en cada extremo de su densidad y para ambos signos de la cuota, un total de 312 problemas polinómicos y 8.264 nodos de Bernstein racionales. Se comprobaron también los parámetros de las seis reglas BAL y tres RATES y las 42 instancias e2sos, con 260 celdas cuárticas. La auditoría comprueba la positividad de las cotas escritas en las tablas mediante un criterio de Bernstein separado del optimizador que las construyó. Las cinco IP4 usan intersecciones de firmas independientes y el techo de independencia válido al b de la cartera. La familia LIFT4 tiene cero apariciones. La formalización Lean del trayecto completo grafo→410 tipos sigue abierta. [Comprobación de las cuotas](slab191_quotas.py), [recibo](slab191_quota_gates.json)

## Dos orillas independientes dentro de un 2K₂ y el coste de su resto

Para cuatro raíces inducidas de tipo 2K₂ se eligen dos familias A,B de firmas admisibles, disjuntas entre sí. Cada firma es no vacía y cada par de firmas de la misma familia tiene intersección no vacía. La ausencia de triángulos hace independiente cada orilla. Sea R el resto de masa r y energía e_R. Con A y B en lados opuestos, orientamos al azar un corte óptimo de R. La energía interna esperada es c(R)+(P−e_AB−e_R)/2. Si el coste de todo corte físico es al menos I y c(R)≤a r²+2d e_R, se obtiene

\[
P-e_{AB}-e_R+2ar^2+4d e_R-2I\ge0.
\]

Cuando r=0, los términos residuales se anulan. Para r>0 se usa BCL sobre pesos de R reescalados a uno. Se ensayaron los pares (a,d)=(2/47,0), (443/12275,12/491), (49741/943525,−1200/37741) y (0,1/4). Los dos últimos sitios libres permiten multiplicar la expresión por el cuadrado de la media de cualquier vector real sobre las nueve firmas. [Lema de dos orientaciones](ResidueOrient.lean), [mayorante por dilución](ResidueImproved.lean)

Las 180 elecciones no ordenadas de orillas generaron 720 matrices simétricas de tamaño nueve por instantánea. En seis instantáneas de las bandas de 477/20000, las 4.320 matrices son **definidas positivas** sobre la marginal racional guardada. La prueba se hizo por eliminación de Bareiss, verificando los 38.880 menores principales iniciales estrictamente positivos. Así, en estas seis marginales, ningún vector de nueve firmas en esta familia de cortes puede producir precio negativo. La misma conclusión vale para sumas no negativas de estos cuadrados. El resultado depende del marginal concreto y de los cuatro mayorantes elegidos. Las bandas occidentales usan I=799/20000 y las orientales I=7949/200000, reforzado a 1997/50000 cuando hi≤49019/160000. [Recibo exacto](slab477_residue_exact.json), [controles físicos](slab477_residue_controls.json), [instantáneas por SHA](site7_prices.json)

