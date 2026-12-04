# Varianza del grado en el antivecindario y separación condicionada

Sea uv una arista del grafo ponderado, R el antivecindario común y k un vértice de R. En R, S=R∩N(k) es independiente. Se usa el corte (S,R∖S) en las dos orientaciones frente a (N(u),N(v)). Con las notaciones del [precio del antivecindario](RESIDUE_ROWS.md), cada orientación tiene coste al menos I. Su semisuma menos I es

    (P−C_XY+e_R)/2 − ∑_{z∈S} w_z D_R(z) − I.

La energía del corte de R es e_R−∑_{z∈S}w_zD_R(z), contando las aristas una vez. Al promediar k con la ley normalizada en R se recupera el segundo momento de D_R. Si la masa residual es cero, el suceso marcado carece de masa. Se puede condicionar en las adyacencias de una cuarta raíz y multiplicar cada precio por el cuadrado de la esperanza condicional de una función racional de una firma de cuatro raíces. Esto da una fila de orden ocho. La raíz adicional y las dos posiciones del cuadrado se muestrean iid. Una coincidencia de vértices conserva las dos desigualdades físicas.

Como cada orientación ya es una política del catálogo RC4, basta exportar ambas. La semisuma verifica exactamente el precio nuevo con el mismo vector en las dos políticas. Se comparó contra los cuatro precios que usan el corte aleatorio, la cota constante BCL y las dos rectas (la ascendente ya mejorada por dilución). La separación es distintiva frente a esos cuatro en la dirección ensayada. Su propagación a todas las filas RC4 sería redundante.

| Instantánea | Semisuma más negativa en una dirección donde los cuatro precios anteriores pasan | Políticas exportadas |
|---|---:|---:|
| c6mid239, [47597/160000,12077/40000] | −1,1106291·10⁻⁹ | 8 |
| c8central239, [4973/16000,50441/160000] | −5,9719144·10⁻⁹ | 4 |
| c8central239, [50441/160000,3197/10000] | −4,2353682·10⁻⁹ | 8 |

El cálculo previo de precios sobre hist_4 se cotejó con una segunda enumeración. Para cada uno de los 410 grafos se enumeraron inyecciones de las raíces; se fijó uno de los seis pares exteriores para el coste, dejando los otros dos vértices para el producto de pesos. Las multiplicidades se contaron con enteros. Al combinar los 410 coeficientes con las masas del primal, el resultado coincide como fracción en los 8.200 coeficientes de las veinte políticas consideradas por ambos bancos. La ley usada es la normalización racional de los flotantes del primal, truncados a cero en las componentes negativas. El fichero de cada primal se guardó junto a su hash en los recibos. La realización física de estas leyes no es un supuesto del test.

[Recibo c6](residue_RC4_replay.json) · [Recibo c8](residue_RC4_c8_replay.json) · [Direcciones c8 listas para el solver](residue_RC4_c8_directions.json) · [Segundo contador](verify_residue_star.py).

Los ensayos excluyen instancias concretas de marginales. Se requiere una cartera completa de coeficientes negativos sobre las 410 extensiones antes de excluir el intervalo de densidad correspondiente. El piloto de compra de ambas mitades con techo adicional sobre el desequilibrio residual no superó el comparador en 7.159 evaluaciones de una de estas marginales. Una candidata anterior sobre una marginal viva también dejó de separar cuando el solver reemplazó el archivo; las cifras de esta tabla usan únicamente instantáneas congeladas.
