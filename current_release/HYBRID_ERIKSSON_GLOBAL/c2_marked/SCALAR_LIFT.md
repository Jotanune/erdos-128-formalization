# Obtener una restricción de orden ocho a partir de dos certificados de orden ocho

Sea f una función sobre los siete tipos sin triángulos de cuatro vértices. Para un grafo físico fijo con pesos reales normalizados, Z es la media de f en cuatro posiciones independientes. Se eligen f, dos precios racionales L y U y un dominio de densidad y coste mínimo. Un primer dual de orden ocho supone adicionalmente Z≤L y obtiene una contradicción en los 410 tipos. El segundo supone Z≥U y obtiene otra contradicción. En el grafo original rige entonces L<Z<U.

Con otras cuatro posiciones independientes, la esperanza de (f−L)(U−f′) es (Z−L)(U−Z). Las posiciones pueden coincidir en el mismo vértice físico. Sólo se necesita su independencia antes de observar aristas. La desigualdad es de orden ocho, aunque para demostrar sus dos premisas se hayan usado certificados completos de orden ocho. Aplicarla a una mezcla de grafos es lícito cuando cada grafo individual cumple las premisas. El paso de elevar al cuadrado la media de una distribución formal arbitraria carece de esa justificación. [Identidad formal](BootstrapFour.lean)

## Ejemplo activo a 239/10000

En el orden de Eriksson, f toma los valores (0,14,7,28,21,11,4). Los dos certificados fijan L=16907/1250 y U=140059/10000 bajo β≥19/800, densidad en [47597/160000,12077/40000] y coste de todos los cortes al menos 3947/100000. Cada dual tiene una sola hipótesis auxiliar sobre Z y ninguna fila de este nuevo tipo. El certificado final para [47597/160000,3/10] opera con β≥239/10000 y coste de todos los cortes al menos 1/25. En ese intervalo están demostradas las tres premisas de importación. Los dos recuentos auxiliares suponen 820 comparaciones adicionales a las 9.020 de la cobertura mundial. [Certificados y hashes](../c4_master/anchors/2bdebaa4573ae228d2d1ee9a347196926789d118b5fbc3835f8f8cc8155ea27d.json) · [Prueba universal](../ENTREGA_489/RESULTADO_MUNDIAL_239d10000.md)

La inversión de Möbius de los patrones etiquetados da una descripción mediante densidades de homomorfismos. Si ρ es la densidad dirigida y D el grado ponderado bajo una muestra de vértice, entonces

    Z = 168ρ − 540 E[D²] − 126ρ² + 220 E[D³] + 828 t(P₄) − 351 t(C₄).

Aquí P₄ es el camino de tres aristas y C₄ el ciclo de cuatro. La identidad se comprobó en cada patrón etiquetado y en tres ciclos ponderados con muestreo con reemplazo. El nuevo límite controla conjuntamente la dispersión de grados, la correlación de los grados de extremos adyacentes y el segundo momento de los codegrados. [Inversión y controles físicos](../c4_master/four_contrast_identity.json)

## Separación para umbrales inferiores

El ensayo siguiente calcula extremos para varios contrastes en una misma relajación física. Se reutiliza la base del simplex al cambiar de dirección. Se racionalizan los multiplicadores únicamente para los contrastes con mayor violación del producto en la ley adversaria. Los extremos que pasen un recuento independiente se pueden usar también sobre subintervalos o umbrales mayores siempre que se satisfaga el piso de corte declarado. Una mejora universal exige una nueva cobertura de todas las densidades.
