# Cierre Lean del corte barato a 0,02397

**Lean 4.21.0 demuestra que, en todo grafo simple finito libre de triángulos con pesos reales no negativos de suma uno, la existencia de un corte de coste interno a lo sumo \(1/25\) implica \(\beta<2397/100000\).** El enunciado cuantifica sobre el corte inicial antes de minimizar u orientar. [Teorema final](CheapDiscountEndpoint.lean) · [Recibo del compilador](CheapDiscountEndpoint_receipt.json).

El teorema es `CheapDiscount.inexpensive_cut_bound`. Su única lista de axiomas es `propext, Classical.choice, Quot.sound`. El recibo congelado incluye los SHA-256 de las 37 dependencias locales con sus objetos, de las fuentes externas directamente importadas y de la tabla racional. Su SHA-256 es `968abad1d05585ce3e8b466d9bbe5a02cb0ac13d36e0f9b4f18b4ec671f3280d`. [Inventario congelado](cheap_formal_freeze.json).

## Del grafo al cálculo

| Módulos | Hecho comprobado |
|---|---|
| CheapDiscountReduction, CheapDiscountModel, CheapPhysicalShore2397, CheapGeometry2397 | Un contraejemplo con cualquier corte barato produce todas las restricciones de un único modelo escalar con \(39/100\le x\le41/100\), \(0\le f\le1\) |
| CompletedAnchor, AveragedAnchor | La compra en la vecindad independiente y su complemento proporcionan un techo para el déficit \(D\) en todos los sitios |
| BiasedRoot, BiasedPhysicalCut | La segunda raíz, escogida proporcionalmente al grado, produce un corte físico y un coste cruzado explícito |
| BiasedTrace, BiasedGraph, VarianceAndTail | Los caminos de longitud dos, la ausencia de triángulos y Cauchy controlan la correlación, el déficit y la varianza |
| DiscountOperator, BiasProjection, ShoreBias | El núcleo de signos satisface la contracción \(4/27\) y las cotas sobre la corrección del coste cruzado |
| CheapIntervals, CheapMeshGeometry, CheapMeshQuadratic, CheapMeshInversion, CheapMeshCost, CheapMeshVerify | La evaluación por intervalos sobre números reales se deduce de tests racionales verificables en el núcleo |
| CheapMeshGroup000 a CheapMeshGroup014, CheapMeshClosed | El árbol binario cubre el rectángulo inicial. 225 hojas contradicen el coste del segundo corte. Una contradice la cota geométrica \(\Phi\ge0\) |

Las hojas usan `decide +kernel`. [Árbol con todos los precios](lean_mesh_data.json) · [Ensamblaje del recubrimiento](CheapMeshClosed.lean). La demostración escrita usa dos verificadores independientes de 8.892 y 19.440 rectángulos y un control de 1.126 asignaciones de raíces en seis grafos. [Demostración matemática](CHEAP_IMPROVED.md) · [Recibo matemático](freeze_2397.json).

## Reproducción

El siguiente orden usa el directorio aislado, las bibliotecas recibidas de la suite y la versión local del compilador. Un módulo se ejecuta en una sola hebra con límite de 55 segundos de Lean y 57 segundos de pared. Las recetas utilizan la tabla racional de 226 hojas y grupos de 16 hojas.

```text
python -B make_lean_mesh.py
python -B make_mesh_modules.py 16
python -B replay_formal.py
python -B freeze_formal.py
```

Los módulos relativos al techo regional de densidad a 0,0239 o a 0,02375 se verifican y documentan por separado. [Cotas regionales](DENSITY_PROOFS.md).

