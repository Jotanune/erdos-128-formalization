# Obligaciones abiertas

<!-- world_now -->
Congelado 477/20000. Se investigan los umbrales inferiores 119/5000 y 19/800. Siguen abiertos el objetivo universal 1/50 y el enlace formal completo de las familias físicas con los precios de permutación. [Manifiesto Lean](c2_global/finite_lift/kernel_manifest.json)
<!-- endworld_now -->

<!-- c4 -->
El siguiente umbral se estudia con segmentación por densidad, reglas de cuotas fraccionarias y cuadrados con dos muestras independientes. La aceptación requiere el recuento íntegro de cada segmento. Sigue abierto el enlace Lean entre los precios físicos y la clasificación completa. [Contrato](c2_marked/DENSITY_SOS.md)
<!-- fin c4 -->

<!-- discount-cycle -->
El descuento de 10⁻⁹ bajo 3/125 está congelado. Se estudia un descenso a 0,02397 con un corte barato reforzado. El ensayo a 0,0239 se extiende a las colas sin presuponer el valor del corte. [Ensayo exterior](c2_marked/WORLD_CONTRACT.md)

**Frontera vigente.** El siguiente objetivo es β≤3/125. Para bajar de ese valor hace falta tratar también la rama de corte barato con un argumento más fuerte. Los intervalos ya cerrados a 0,0243 están congelados. [Prueba de cuatro intervalos](ENTREGA_489/RESULTADO_0243.md) · [Cuatro certificados congelados](ENTREGA_489/global_243d10000/FREEZE.json) · [Certificado único alternativo](ENTREGA_489/c3w243/c3w243_receipt.json)

**Objetivos vigentes después del cierre matemático de 489/20000.** Completar el teorema Lean desde el grafo, en particular los puentes físicos B05, B07, B08 y B09 y el enlace entre el cálculo etiquetado y su esperanza. Para 0,0244 y 0,0243 hay que volver a pagar las guardas en el nuevo umbral o eliminarlas del certificado. El acoplamiento con la cota de corte barato β≤3/125 permite explorar la banda mayor [1243/5000,3197/10000]. [Demostración de 489/20000](ENTREGA_489/RESULTADO.md) · [Cobertura por origen](ENTREGA_489/COVERAGE_489.json) · [Certificado de 0,02444995](ENTREGA_489/02444995/FREEZE.json)

**Desde el extremo universal.** Queda por certificar un umbral estrictamente menor que 49/2000 − 2⁻⁴⁰. Ensayar el bosque fuera de su banda exige reproducir dominios y holguras de cada familia para el nuevo parámetro. Para 489/20000, el descarte de una pareja racional por incompatibilidad de marcas exige todavía un dual uniforme sobre el dominio completo de la hoja. [Contrato](c2_marked/CONTRACT.md) · [Frontera](regional/frontier.json)

**Cota universal.** Para $\beta\le489/20000$ falta una contradicción uniforme bajo la hipótesis de un contraejemplo estricto, en los 16 orígenes que conserva el bosque o en una relajación global alternativa. Una columna agregada con máximo positivo y una marginal de optimizador con autovalores o masas negativas no resuelven esa disyuntiva. Se conservan las 3.208 geometrías racionales y los identificadores originales. [Frontera](regional/frontier.json) · [Ablación](ABLATION.md)

**Realizabilidad.** Dos órdenes de muestreo de una misma ley tienen las mismas 38 marginales incoloras de orden seis. La igualdad de esas marginales acopla los modelos pero admite distribuciones formales. Una vía específica es conservar, además, la segunda arista del matching y los colores al proyectar. Merece una optimización sólo si una desigualdad física demostrada separa un nuevo adversario del programa conjunto y su dual se puede reparar en ambos niveles. Un corte positivo en una marginal histórica sigue permitiendo otras marginales en la misma caja. [Puente exacto](audit/bridge_REPORT.md) · [Programa conjunto](regional/joint.py)

**Antivecindario.** Cerrar la banda intermedia de $Q/\rho$ requiere uniformar el descuento marcado, o probar que allí se activa una guarda ya demostrada. El criterio de precio condicionado depende de la energía del cruce entre las dos vecindades residuales en la misma raíz. Un paso falsable es acotar esta energía junto con la dispersión de C086, desglosando según los colores del matching. [Criterio y ramas](MATCHING_CRITERION.md)

**Formalización.** Los módulos nuevos certifican identidades, signos, proyección, optimización de precios y la lista aritmética de columnas del certificado nativo. La derivación completa de las operaciones físicas sobre un grafo y su traducción automática a todos los coeficientes del SDP aún combina texto matemático y Python exacto. No se ha compilado aquí un nuevo teorema Lean de extremo a extremo para el umbral universal propuesto. [Auditoría de Lean](audit/AUDIT.md) · [Módulo de proyección](audit/bridge_lift.lean) · [Aritmética de orden ocho](global/GlobalN8.lean)

**Escalones inferiores.** El criterio de congelación de $489/20000$ sigue pendiente. Los umbrales $488/20000$, $243/10000$, $3/125$ y $1/50$ no se deducen de los resultados de esta entrega. Cada nuevo umbral exigiría además recalcular las guardas y sus premisas con el nuevo valor de $b$.

