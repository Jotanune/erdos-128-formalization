# Vías descartadas y motivo exacto

<!-- four_pair_scope -->
En los 34.716 productos distintos de la prueba occidental a 19/800, sólo seis expectativas fueron negativas y las seis correspondieron a polinomios de la densidad. En el ensayo oriental a 477/20000 aparecieron siete, una de ellas incorporó el presupuesto del corte de un antivecindario común. Se contaron exactamente todos los signos en cada marginal. [Oeste](c4_master/p9west2385_5683d20000_1847d6400_physical_four_pairs_19d800.json) · [Este](c4_master/p9east2385_49019d160000_4973d16000_physical_four_pairs_477d20000.json)
<!-- endfour_pair_scope -->

<!-- four_cone -->
En [47597/160000,3/10], el dual de 239/10000 usa 410 filas. Al borrar la única fila del producto de cuatro vértices, 237 precios pierden el signo negativo a multiplicadores fijos. Una distribución racional sobre los 410 tipos tiene esperanza estrictamente positiva para cada una de las otras 409 filas. Por dualidad elemental, incluso reoptimizando sus pesos no negativos, esas 409 filas por sí solas no pueden dar un precio estrictamente negativo en los 410 tipos. El enunciado se refiere a ese conjunto finito de filas activas. [Distribución y mínimo exactos](ENTREGA_489/ablate_anchor_c8warm239last_47597d160000_3d10.json)
<!-- endfour_cone -->

<!-- world_central -->
El sistema escalar de varianza de dos raíces admite perfiles exactos en la banda central, incluso imponiendo la cota de densidad y varianza usadas en el primer intento. Su existencia limita ese sistema de desigualdades. Algunos intervalos sí admiten pisos más altos tras usar el coste de intercambio de un vértice. [Contraejemplos escalares](c2_physical/next/cheap_improve/central_obstructions.json) · [Piso físico hasta densidad 3/10](c2_physical/next/cheap_improve/paired_239d10000_1d25_3d10_0.json)
<!-- endworld_central -->

<!-- degree7 -->
Las 34 marcas por número de aristas y grado y las 111 marcas por órbita completa de un sitio en un tipo de seis dieron precios no negativos sobre seis marginales de 477/20000, también al reprecificar a 191/8000. El obstáculo en esas seis distribuciones persiste con el presupuesto lineal de grado marcado. En cambio, una marca de este tipo sí mejora ligeramente el coste de un certificado auxiliar sobre otro dominio. [Implementación del recuento](margin/closure489/site7_rows.py)
<!-- enddegree7 -->



<!-- transport239 -->
Se probaron 65.712 precios de transporte entre dos clases independientes sobre dos marginales centrales. Todos fueron positivos, a pesar de que la compra sí mejora estrictamente 1.150 de los 1.734 controles físicos. Esas dos listas de precios no separan las marginales ensayadas. [Recibo](margin/closure489/upt_transport_barrier.json) · [Prueba del traslado](margin/closure489/TransportEight.lean)
<!-- endtransport239 -->



<!-- search239 -->
Los dos precios exactos de completación de una familia independiente de firmas, con el primer precio multiplicado por cuadrados de firmas, se ensayaron en las 40 familias maximales de siete tipos de cuatro raíces. No apareció una violación superior a la tolerancia de separación en ninguno de los dos primales estudiados. Sí hubo separación cuando se permitió un corte general con un cuadrado de firmas. [Condiciones](c2_marked/INDEPENDENT_PURCHASE.md) · [Primal de la banda](c4_master/c4x240_independent_buy.json) · [Primal de la mitad superior](c4_master/c4hi240_independent_buy.json)
<!-- endsearch239 -->

<!-- c4 -->
A 3/125, el maestro C3 de banda entera dejó un máximo positivo. La ley concreta viola un cuadrado ponderado por la densidad y una compra cúbica con cuota interior. Las 35 configuraciones probadas sobre el matching no dieron mejora, y en los ensayos de las dos biparticiones el producto ensayado permaneció positivo. El objetivo universal sigue abierto en este escalón. [Distribución de C3](c2_global/ratchet/c3w240c.json) · [Productos de cortes ortogonales](c2_physical/next/fractional/orth_c3w240c_primal.json)
<!-- fin c4 -->

<!-- discount-cycle -->
El precio condicionado de pentágonos deducido del preprint de Xu dio 0 separaciones de 508 precios distintos en tres distribuciones del SDP. Se ensayaron todas las uniones de firmas de tres raíces. La entrada externa queda fuera de las cotas anunciadas. [Contrato y normalización](c2_marked/PENTAGON_CONTRACT.md) · [Cálculo](c2_marked/pentagon_probe.py) · [Preprint de Xu](https://arxiv.org/abs/2610.40691v1)

La auditoría histórica de la v1 de Ferudun registra dependencias ausentes en su verificador. Se revisó de nuevo la publicación; las pruebas congeladas de este proyecto usan las dos colas de BCL. [Auditoría del antecedente](../Investigacion_Posterior/R3_CIERRE/FERUDUN_CONDICIONAL_Y_UMBRAL_D7.md) · [Prepublicación de Ferudun](https://arxiv.org/abs/2606.28041)

**Copiar los precios de 489/20000 al siguiente escalón.** Recalculadas todas las filas a 0,0244 con los mismos multiplicadores, sólo 201 de 410 coeficientes son negativos y el máximo se vuelve positivo. El fallo afecta a esta combinación fija. Las guardas de hipótesis deben además revalidarse al umbral nuevo. [410 coeficientes recalculados](c2_marked/retarget_61d2500.json)

**Proyección incolora común como prueba de compatibilidad.** Cuatro pares racionales coinciden en los 38 tipos incoloros y violan una condición necesaria de extensión a una ley común de ocho muestras coloreadas. En el origen 43 la ley de ocho exige probabilidad positiva en tipos coloreados de seis declarados ausentes. Interpretar la coincidencia incolora como realizabilidad queda descartado. [Separador exacto](c2_marked/support_43.json)

1. **Independencia después de mezclar cortes.** Dos realizaciones con masas $x_1\ne x_2$ y pesos $p,1-p$ dan $P(XX)-P(X)^2=p(1-p)(x_1-x_2)^2>0$. Imponer la igualdad a toda la envolvente convexa por caja descartaría mezclas válidas. A masa fija sí se puede comparar la razón $P(A\cap X)/P(A)$ para dos sucesos disjuntos de la última muestra. El puente conserva además las relaciones de densidad aplicables a toda la caja. [Lema formal](regional/CutMoments.lean) · [Prueba por testigo](audit/bridge_REPORT.md)
2. **Repetición de la desigualdad lineal de los extremos de $x$.** R3 ya la imponía para los 212 patrones de cinco sitios. La marginal del origen 43 satisface los 212 intervalos y requiere al menos dos razones distintas para la masa de una misma orilla. La localización del producto $(x-a)(b_x-x)$ con cuatro sitios sí la separa. [Cálculo exacto](regional/adversaries.json)
3. **Dos orientaciones con multiplicadores escalares constantes.** Intercambiar las aristas del matching identifica ambas columnas tras el promedio incoloro. El cálculo dio igualdad en los 410 tipos. Conservar colores, una marca o una compra dependiente del precio evita esta identidad. [Argumento y recuento](audit/AUDIT.md)
4. **Aplicar el tope de densidad a partir de una media formal.** Una media de densidad en la banda no acredita que cada componente físico esté en ella. Las nuevas contracciones con $\bar\rho=3197/10000$ se usan sólo en una rama con esa hipótesis. [Demostración](audit/AUDIT.md)
5. **Convertir $0,024758$ en un suelo de imposibilidad.** La repetición de la exploración de Eriksson dio ese mínimo para sus parámetros y reinicios. No proporcionó un certificado de optimización universal. Además, $d_\star$ incumple exactamente la igualdad de densidad de una arista libre en dos sucesos de seis sitios. [Escaneo original](audit/saturation_original.log) · [Razones exactas](global/density_split.json)
6. **Separar $d_\star$ añadiendo sólo productos de grados o el precio escalar probado.** Todas las 1.473 filas de productos y la mejor tangente incolora evaluada tienen esperanza positiva en esa distribución. Toda combinación no negativa de esas filas conserva el signo. Otros conos y marcas siguen disponibles. [Productos](structural/DEGREE.md) · [Tangente](structural/moment6.json)
7. **Contar como hoja una exclusión de marginal.** En el puente 6/8 se obtuvo un separador para todos los archivos. Al retirar la marginal y conservar sólo los once sumandos y los controles de densidad, 63 intervalos ensayados quedaron sin certificado de exclusión. Las pasadas de SCS y los límites alcanzados por HiGHS dejan indeterminada la factibilidad exacta. Este resultado limita lo que estos ensayos acreditan. [Barrido](audit/bridge_density.json) · [Resultados numéricos](global/ablation.json)

Reabrir estos caminos exige una diferencia verificable, como una nueva marca conservada en ambas proyecciones, un presupuesto conjunto demostrado o un dual racional uniforme. Un fallo de separación no constituye un contraejemplo a la cota.

