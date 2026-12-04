"""Individual primary records for the remaining historical Checkpoint1 cards."""

SERIES = {
    "A": "01 02 03 04 05",
    "AH": "01 02 03 04 05",
    "ALG": "01 02 03",
    "ALT": "01 02 03 04",
    "AMP": "01 02 03 05 06",
    "AW": "01 05 06 07",
    "B": "04 05 06 10 12 15",
    "BC": "01 02 04 07",
    "BD": "01",
    "BN": "01 02 03 04 05",
    "C": "01 02",
    "CQ": "01 02 03 04 05 06 07",
    "DC": "01 02 03 04 05 06 07",
    "DE": "01 02 03",
    "DG": "01",
    "DP": "01 02 03",
    "DS": "01 03 05 06 07 08",
    "DT": "01 04 05 08",
    "E": "701 702 703 704 705",
    "EDM": "01 02 03 04",
    "EY": "01 02 03",
    "F": "01 13 14 15",
    "FG": "02 03 04 06 07 08",
    "FR": "01 03 06 07 09",
    "G": "01 02 03 04 05 06 07 08 11 12 13 15 16 17 19",
    "H": "01 02 03 04 05 06 07 08 09 10 11 12",
    "HC": "01 02 03 04 05 06 07",
    "HY": "01 05 10",
    "I": "01 02 03 04 06",
    "IP": "05 10 11",
    "JP": "01 02 03 05 06 07 08",
    "KQ": "01",
    "KS": "02 08 12 13 15",
    "LC": "01 02 03 04",
    "LP": "01 02 03 04 05",
    "LZS": "35 38",
    "LZSC": "2",
    "LZST": "1",
    "M": "211 216",
    "MA": "08",
    "MB": "01 02 03",
    "MG": "04 05 09",
    "MS": "01 02 04 08 09",
    "MX": "06 07 08 09 10",
    "NR": "01 02 03",
    "NY": "02 06 07 08 13 16 21",
    "OF": "04 05 06 11",
    "P": "01 02 03 04 05 06 07",
    "PB": "01 02",
    "PO": "02 03",
    "PT": "01 02 03 04",
    "R": "03 04 05 06 07 08 09 10 11 12 13 14 15 16 17",
    "RB": "02 03 04 05 06 07 08",
    "RG": "01 03 07 08",
    "RI": "01 02 03 04 05 06 07",
    "RS": "01 02 03 04 05 06 07",
    "RT": "06 15",
    "RZ": "05 10 11 12 13",
    "S": "01 02 03",
    "SA": "01 02",
    "SE": "01 05 07 08",
    "SM": "01 02 03 05",
    "SS": "54",
    "SW": "01 02 04 05 07",
    "T": "01 02 03 04 05 06 07",
    "TB": "01 02 03",
    "TH": "01 02 07",
    "TN": "01 02",
    "V": "01 02 03 04 11 13 14 15",
    "VG": "01 02 03",
    "VH": "01 02 03 04 05",
    "VQ": "04",
    "W": "01 02 03 04 05",
    "WN": "02 05 06 07",
    "WR": "01 02 03 04 09",
    "Y": "01 02 03",
}
SCOPE = {
"A":"Mezclas de ramas dentro de una misma celda de capacidades; se distinguen los certificados algebraicos de los soportes encontrados por LP.",
"AH":"Mitades de cuotas reales del grafo de Möbius de ocho sitios, sus preimágenes y su vecindad de edición.",
"ALG":"Identidades homogéneas en el cono de facetas fijado; la dominación de un coste físico requiere la factibilidad de cada rama.",
"ALT":"Alternativa exacta de pertenencia o separación para los conos de gasto fijados de Vega.",
"AMP":"Modelo de dos polos y patrones; el mapa del soporte, su proyección y la reposición de coordenadas son hipótesis distintos.",
"AW":"Poda e interpolación de ventanas circulares después de fijar la completación de Andrásfai.",
"B":"Construcción física desde un independiente o mediante mitades complementarias de los bloques del soporte.",
"BC":"Conversión entre densidad de corte y coste interno contando una arista por pareja no ordenada.",
"BD":"Cambio de signo al restituir el término lineal en la combinación de momentos.",
"BN":"Relajación condicionada por núcleo impuesto, normalización, y pruebas exactas de pertenencia a sus proyecciones.",
"C":"Intercambios sobre una misma bisección y probabilidad del evento coloreado.",
"CQ":"Bandas donde una cuota de un núcleo circular y de su complemento produce una misma mitad física.",
"DC":"Acoplamientos sobre el grafo etiquetado de quince tipos formado por Petersen y cinco estrellas exteriores.",
"DE":"Bloques de un testigo de Hall sobre una mitad óptima y requisitos para conservarlo tras el borrado.",
"DG":"Transporte entre dos copias regulares, con cuota de cada copia fijada antes de interpolar.",
"DP":"Contabilidad de las aristas retiradas y de los segundos momentos en las condiciones prescritas de una banda.",
"DS":"Compra tras retirar una vecindad o un independiente de tipos completos y evaluación en residuos propios concretos.",
"DT":"Descenso entre ocupaciones de una misma cara conservando la fuente y el coste de devolverla al grafo original.",
"E":"Envolvente de máscaras de siete posiciones y prueba de pertenencia o separación en el cono considerado.",
"EDM":"Emparejamientos enteros, certificado dual por conjuntos impares, desempate y extensión a capacidades enteras.",
"EY":"Momentos de una arista orientada de una orilla; las filas de grado exterior nulo requieren la convención expresada.",
"F":"Transferencia por homomorfismo, catálogo finito de grafos maximales y cuotas enteras con marcas independientes.",
"FG":"Relajación de momentos a seis posiciones, adjuntos de proyección y ejemplos de Gram copositivos o semidefinidos.",
"FR":"Precios de intercambios modales y restricciones combinatorias de los bloques de una ocupación óptima regular.",
"G":"Elección de orientación, ocupación o transporte de Hall compatible con una sola fuente y una sola matriz física.",
"H":"Comparación de un residual propio con un núcleo por pureza, cobertura de raíces y presupuesto de varianza.",
"HC":"Cotas armónicas de una compra bajo la distribución ponderada de grados que fija la ficha.",
"HY":"Composición de testigos de respuestas conjuntas; los dos momentos y el recíproco se evalúan en una misma ley.",
"I":"Selector del cociente, reserva y coste de fusionar y restaurar el bloque en la reducción inductiva.",
"IP":"Construcción de instancias marcadas y alcance de su operador en la versión específica del expediente.",
"JP":"Recubrimiento de anticompletitud por exteriores de aristas y variación de pesos en el mismo soporte.",
"KQ":"Aplicación de una cota publicada de densidad local bajo cuota 3/5; el paso a pesos usa blow-ups.",
"KS":"Cuotas generales, iteraciones de densidad local y correcciones por integridad en el resultado de Keevash y Sudakov.",
"LC":"Máximos locales en las ponderaciones de circulantes primos y consecuencias para el desempate de óptimos.",
"LP":"Clasificación estructural publicada de los grafos con propiedades de vecindad común y auditoría de argumentos de la literatura.",
"LZS":"Comparación de dos clasificaciones de cintura impar y el alcance exacto de la construcción de Ebsen.",
"LZSC":"Umbral homomorfo al prohibir un solo ciclo, con distinción entre órdenes suficientemente grandes y los restantes finitos.",
"LZST":"Umbral homomorfo al prohibir triángulos y pentágonos, incluidos el ancho estricto y la dependencia del orden del blanco.",
"M":"Propagación de incidencias sobre los bloques de tres masas positivas; el censo asociado tiene hipótesis adicionales.",
"MA":"Separación para seis raíces elegidas con balance exacto; las masas aproximadas quedarían fuera.",
"MB":"Exclusiones regionales a partir del excedente de un solo tipo y de la cuota física en la orilla menor.",
"MG":"Secantes y tangentes en la relajación de raíz con costes de color y condiciones necesarias en el pentágono.",
"MS":"Umbrales cromáticos, grafos homomorfos a ciclos y construcciones de agudeza bajo cintura impar prescrita.",
"MX":"Restricciones del soporte libre de dos aristas independientes inducidas, ocupaciones del pentágono y costes de una orilla.",
"NR":"Exactitud de ficheros concretos de salida de la relajación: normalizaciones, menores principales y realizabilidad.",
"NY":"Modelos de Andrásfai y argumentos de estabilidad/editado utilizados en la prueba de Norin y Yepremyan.",
"OF":"Extensiones marcadas y presupuestos de grado y codegrado en una instancia ordinaria de orden veintidós.",
"P":"Combinar reserva, signos y pago de mezcla en una sola instancia de Hall o de separador.",
"PB":"Numeradores y valores de un operador de reserva en sus cajas racionales de entrada.",
"PO":"Regularidad, identificación de gemelos y rectángulos de incidencia en el grafo de control.",
"PT":"Filtrado de ingresos y transferencias desde una mitad residual para el núcleo de diez originales.",
"R":"Partición anterior de la ventana por altura, dispersión, transversal de pentágonos y posición de la raíz.",
"RB":"Coeficientes de Gram, filas de facetas y marginalizaciones identificadas en el sistema histórico de seis posiciones.",
"RG":"Factorización o localización del observable de Gram sobre las posiciones y las raíces indicadas.",
"RI":"Compras de vecindad y estructuras extremales en una misma mitad; las cuotas ordinaria y ponderada se consignan por separado.",
"RS":"Soporte ocupado por una mitad óptima y libertad del complemento en la instancia que se seleccionó.",
"RT":"Igualdades y conjeturas publicadas del problema de Ramsey–Turán con independencia acotada.",
"RZ":"Selección de mitades y estimaciones de codegrado en la fuente de Razborov, con sus cuotas y normalizaciones.",
"S":"Selección del objeto de soporte mínimo o del maximizador, manteniendo el orden de los desempates de la ficha.",
"SA":"Transferencias locales ponderadas y desigualdades del momento de vecindad bajo una ley física.",
"SE":"Exclusión de configuraciones de siete sitios seleccionados en el objeto mínimo, bajo los filtros expresados.",
"SM":"Registros finitos de pruebas de satisfacibilidad o búsqueda sobre grafos etiquetados con guardas de un residual.",
"SS":"Condición aritmética para que una candidata seleccionada siga en una fibra sin empates.",
"SW":"Comparación de ocupaciones en soportes con tres brazos, y reducción de las ramas por grado de incidencia.",
"T":"Cuotas de fuentes seleccionadas y variación por precios de codegrados en una única ocupación óptima.",
"TB":"Omisiones y cuentas de momentos en dos orillas, con normalización por los grados individuales.",
"TH":"Ancla, elección de componente y coloración física de una orilla condicionadas a sus masas y presupuestos.",
"TN":"Filas del modelo de alta energía y residuos de testigos numéricos concretos en la instancia preservada.",
"V":"Máscaras de vecindad admisibles, precio y empates de una relajación residual y su conversión en presupuestos.",
"VG":"Restitución en una variante de doce tipos de Vega, con el tratamiento propio de sus sombras y de la cola.",
"VH":"Retirada completa y posible conservación de un núcleo tripartito dentro de una segunda ocupación óptima.",
"VQ":"Tres pisos distintos sobre los grados de los once sitios de Grötzsch; los tres dominios y sus costes se mantienen separados.",
"W":"Admisión de una cuota física en un núcleo bipartito, con masa de sobrante y aristas del sobrante explícitas.",
"WN":"Censos de nueve tipos y compras al retirar raíces enteras o alcanzar un precio de umbral.",
"WR":"Extremos de cuotas dentro de una cámara, variaciones al cambiar de cámara y controles de saturación en Clebsch.",
"Y":"Altura en función de la densidad y costes de la selección en cajas concretas de varianza."
}
assert SCOPE.keys()==SERIES.keys()
KEYS={p+m:p for p,values in SERIES.items() for m in values.split()}
assert len(KEYS)==336

SPECIAL={
"barrera del mecanismo histórico con testigo y guarda especificados":"""ALT04 LC02 LC04 DE03 TB02 EY03 CQ05 CQ06 W05 FR07 I06 T07 G03 G05 G12 G13 H07 H09 H12 HC07 E705 KS15 PO02 R15 R17 AH02 NR01 NR02 PB02 F13 FG06 FG07 DC05 DC07 BN03 BN04 TH07 TN02 HC06 SM03""",
"errata documentada en una deducción o una versión concreta de la fuente":"""BC02 LP05 EDM03 NY06 BD01 R07""",
"muestra, búsqueda o computación literal de alcance finito":"""A04 A05 SM01 SM02 ALT02 AW05 WN02 CQ07 VG01 E702 E703 E704 TN01 FG08 PB01 F14 F15 IP05""",
"instancia histórica de relajación, con condiciones de realizabilidad u otras filas externas":"""ALG02 ALT03 RG03 RG08 IP10 RB02 RB03 RB04 RB05 RB06 RB07 RB08 BN01 BN02 BN05 NR03 FG02 FG03 FG04 MG09""",
"implicación auxiliar con el antecedente indicado, pendiente de una activación adicional":"""AMP06 VH04 S01 I04 I03 DT08 G02 G06 H01 H11 SE01 RS05 TH01 VG02 HC02 HC03 PT04 IP11 SM05 ALG03 A01 A02 A03 MA08""",
"antecedente de la literatura o variante demostrada en el expediente particular":"""LZS38 LZS35 LZST1 LZSC2 LP01 LP02 LP03 LP04 BC01 BC04 BC07 KQ01 EDM01 EDM02 EDM04 KS02 KS08 KS12 KS13 NY02 NY07 NY08 NY13 NY16 NY21 MS01 MS02 MS04 MS08 MS09 RT06 RZ05 RZ10 RZ11 RZ13 B05 B06 F01""",
"pregunta formulada en una publicación anterior":"""RT15 RZ12""",
"diagnóstico de una sustitución histórica o de una propuesta abierta":"""TB03 T02 R14 SE07 MG05 VG03"""
}
TYPE={k:kind for kind,keys in SPECIAL.items() for k in keys.split()}
assert sum(len(keys.split()) for keys in SPECIAL.values())==len(TYPE) and set(TYPE)<=set(KEYS)
import json
from fractions import Fraction
from pathlib import Path
from census import OUT
from catalogue_parent_proofs import primary_rows
from catalogue_primary_index import canonical_hash
from catalogue_checkpoint_evidence import Objects,best_passage,printed,sha
from catalogue_checkpoint_objects import receipt as structured_attachment

DATA=OUT/"build/catalogue-checkpoint-remainder.json"

NOTES={
 "ALT04":"Los cuatro conos de rama única admiten separadores en la misma celda para la que sí existe la mezcla de ocho ramas.",
 "A04":"Fracasan como igualdades convexas exactas los 1.077 vectores con estado Optimal. Las otras 201 salidas no conservan una solución dual.",
 "LP04":"Distingue el fichero de matrices y los operadores de Maple del suplemento original de la inferencia combinatoria.",
 "LP05":"En el C5 uniforme se obtiene 12/25>2/5. El segundo contraejemplo usa la matriz de tres átomos que figura en la ficha. Sólo se rechazan estos pasos impresos.",
 "BC02":"La comparación incorpora los dos sentidos posibles de la ecuación publicada y su control sobre C7. La suite no importa ese signo como una hipótesis de BCL.",
 "EDM03":"El contraejemplo consta de dos aristas disjuntas de pesos 1 y 0. Premiar M y penalizar las aristas exteriores sí consigue unicidad.",
 "EDM04":"Las capacidades enteras generales se anuncian al final del artículo. El desarrollo completo no se atribuye al teorema sobre matchings unitarios.",
 "RT15":"El parámetro es ex(n,s); las conjeturas referidas son las de la propia publicación sobre Ramsey–Turán.",
 "G03":"La brecha se refiere a la ley producto con q_e≥1/500 sobre Petersen, incluso al optimizar las amplitudes. El mismo grafo admite otras leyes físicas.",
 "G06":"La inyección del soporte en el host bajo un mapa dado es necesaria. La deducción para el modelo completo se mantiene condicionada.",
 "H09":"La fuente registra la auditoría de dos cálculos y delimita el enlace de los coeficientes con las demandas físicas del matching.",
 "HC02":"Se ha localizado el argumento primario y su individualización. El estado original deja pendiente una revisión independiente.",
 "HC03":"El argumento propuesto para la cota escalar no se identifica con su cifra superada ni con el certificado universal posterior.",
 "SM01":"Sólo se consideran las 46 propuestas archivadas. Cada mínimo se refiere a una matriz y al coste real de sus mitades.",
 "SM03":"La asignación concreta del expediente incumple exactamente 257 de 4.506 asertos; esto no decide la satisfacibilidad del sistema general.",
 "SM05":"No hay conclusión de satisfacibilidad o insatisfacibilidad general para el emparejamiento puesto a prueba.",
 "RB02":"La positividad está condicionada a las filas marcadas del sistema y a su activación en esos soportes.",
 "RB05":"La expansión de los 224 monomios y sus 1.034.880 coeficientes se refiere al expediente histórico concreto. No es un crédito para los 17 duales actuales.",
 "RB07":"La prueba entre los dos adjuntos del modelo histórico no certifica por sí sola el significado de todas las filas físicas.",
 "NR01":"Se comprueban las coordenadas literales de las propuestas, sin convertir un error de ajuste numérico en no realizabilidad de todos los modelos vecinos.",
 "NR02":"Un menor principal negativo en el bloque conservado refuta que esa matriz literal sea semidefinida positiva.",
 "SE07":"El paquete corregido elimina el soporte del caso mediante sus guardas. La función de distribución citada conserva la revisión histórica pendiente.",
 "F14":"La cuantificación finita usa la completitud externa del censo maximal sin triángulos. La búsqueda de nuevos grafos no forma parte del cotejo.",
 "F15":"Las familias de mitades cubren simultáneamente las marcas de cardinal fijado en las filas del catálogo. La conclusión no alcanza órdenes arbitrarios.",
 "IP05":"La matriz marcada de la entrada y el conteo de coeficientes no implican existencia de un nuevo certificado dual.",
 "IP10":"El comportamiento de una revisión del operador sólo se interpreta con sus hipótesis anteriores.",
 "VG03":"Sigue condicionado a la reducción previa de la cola y de los tipos de base que pueden sobrevivir. No se convierte al cierre del intervalo acumulado.",
 "SS54":"Los pesos racionales se eligen de nuevo en el soporte bajo un exceso estricto. La perturbación no mantiene necesariamente todos los desempates anteriores.",
 "VQ04":"El teorema de once sitios de la suite coincide con la tercera implicación (13/38, 3/152). Los otros dos pares (43/125, 241/12500) y (11/32, 5/256) se conservan con sus pruebas históricas.",
 "R14":"El piso anterior se mantiene como antecedente histórico; su mejora dentro del corredor conserva las guardas del corredor.",
 "TH07":"La positividad de las masas y la constancia de grados resuelven pasos diferentes. El testigo refuta la eliminación de la guarda señalada, no todas las selecciones posibles.",
}
PUBLIC={
 "B05":("rigidity","r:window","Rigidity_IndependenceWindow","independence_window_at_two_fifths"),
 "B06":("main","t:forest","Main_ForestArchiveEntire","nominal"),
 "HC03":("main","t:forest","Main_ForestArchiveEntire","nominal"),
 "RZ12":("rigidity","r:window","Rigidity_IndependenceWindow","independence_window_at_two_fifths"),
}

def public_row(k,card):
    doc,tag,m,theorem=PUBLIC[k]
    s=card["statement_fields"]
    if k=="B05":
        assert "alpha≥2/5" in s["hipotesis"] and s["consecuencia"]=="beta≤1/50."
        note="El corolario ponderado de ventana da β≤1/50 en particular para α≥2/5. La demostración original de Razborov figura en el expediente bibliográfico."
    elif k=="B06":
        assert "Todo G finito TF" in s["hipotesis"] and "27/1024" in s["consecuencia"] and Fraction(49,2000)<Fraction(27,1024)
        note="La cota universal estricta 49/2000 mejora 27/1024 para cada ponderación finita. Esto reproduce la desigualdad numérica, independientemente de los pasos de la demostración publicada anterior."
    elif k=="HC03":
        assert "2567/100000" in s["consecuencia"] and Fraction(49,2000)<Fraction(2567,100000)
        note="La desigualdad numérica 2567/100000 se sigue de la cota universal pública. La propuesta histórica de compra armónica queda documentada por separado con sus restricciones originales."
    else:
        assert "ancho ε>0 independiente del orden" in s["hipotesis"] and "α≥2/5−ε" in s["consecuencia"]
        note="La pregunta publicada para grafos ordinarios se deduce del corolario de ventana uniforme para grafos finitos ponderados, tomando pesos iguales con las mismas entradas externas."
    base=OUT/"lean_suite"
    r=json.loads((base/"receipts"/(m+".json")).read_bytes())
    assert r["source"]==sha((base/(m+".lean")).read_bytes()) and r["olean"]==sha((base/(m+".olean")).read_bytes())
    assert "."+theorem+"'" in r["output"]
    subdir=OUT/("main_paper" if doc=="main" else "companions/companion_02_rigidity")
    for lang in ("en","es"):
        assert (subdir/lang/(doc+"_"+lang+".tex")).read_text("utf8").count("\\label{"+tag+"}")==1
    return dict(article=doc,tex_anchor=tag,public_theorem_mapping=True,location_note=note,
                disposition="consecuencia exacta del teorema público bajo las hipótesis de la ficha",
                lean_evidence=m,lean_declaration=theorem,lean_source_sha256=r["source"],lean_object_sha256=r["olean"])

def private_row(k,s):
    default="deducción auxiliar del expediente primario con alcance individual explícito"
    kind=TYPE.get(k,default)
    if k=="F01": kind="entrada publicada del criterio de grado y corolarios de alcance adicional en la fuente"
    if k=="VQ04": kind="comparación parcial con la tabla pública de once sitios"
    return dict(disposition=kind,public_theorem_mapping=False,
                location_note=NOTES.get(k,SCOPE[KEYS[k]])+" "+s["limitaciones"])

def run(*,full=False):
    cards=json.loads((OUT/"build/catalogue-claim-cards.json").read_bytes())["cards"]
    original=primary_rows(cards,KEYS)
    stored=json.loads(DATA.read_bytes()) if DATA.exists() and not full else {}
    objects=Objects(stored.get("objects",{}))
    entries={}
    for k,family in sorted(KEYS.items()):
        s=cards["checkpoint/"+k]
        fields=s["statement_fields"]
        assert canonical_hash(fields)==s["claim_fields_sha256"]
        loc,cols=original[k]
        refs=s["listed_sources"]
        assert fields["hipotesis"] and fields["consecuencia"] and fields["prueba"] and cols[6].split(",")==[r["id"] for r in refs]
        sources={r["id"]:objects.check(r) for r in refs}
        reviews={r["id"]:objects.check(r) for r in fields["auditorias"] if all(z in r for z in ("id","lote","ruta","sha256","bytes"))}
        previous=stored.get("cases",{}).get(k,{})
        if stored.get("locator_revision")==2 and previous.get("source_table")==loc and previous.get("historical_sources")==sources and not full:
            passage=previous.get("matching_primary_passage")
            if passage:
                from catalogue_checkpoint_evidence import text_object,tokens
                assert passage["id"] in (sources|reviews)
                a,b=passage["lines"]
                body="\n".join(text_object(passage["archive"],passage["member"])[a-1:b])
                assert sha(body.encode())==passage["passage_sha256"] and set(passage["matching_terms"])<=tokens(body)
                pin=objects.found[passage["archive"]+"!"+passage["member"]]["sha256"]
                assert pin==passage["source_sha256"]

        else: passage=best_passage(s)
        entry=dict(new_proof_validation=False,historical_series=family,scope_of_series=SCOPE[family],
                source_table=loc,card_sha256=s["claim_fields_sha256"],historical_sources=sources,
                historical_reviews=reviews,historical_universe=fields["universo"],historical_hypotheses=fields["hipotesis"],
                historical_conclusion=fields["consecuencia"],historical_proof_locator=fields["prueba"],
                historical_limitations=fields["limitaciones"],historical_dependencies=fields["dependencias"],
                historical_receipt_status=fields["estado"],**(public_row(k,s) if k in PUBLIC else private_row(k,fields)))
        printed_pages=printed(k,s)
        if printed_pages:entry["archived_publication"]=printed_pages
        if passage:entry["matching_primary_passage"]=passage
        selection=structured_attachment(k,s)
        if selection: entry["structured_artifact_locator"]=selection
        assert any(z in entry for z in ("archived_publication","matching_primary_passage","structured_artifact_locator")),k
        if k=="F01":
            entry["location_note"]="La hipótesis externa AndrasfaiSparse de la suite recibe grafos homomorfos a Andrásfai. La deducción de esa propiedad desde 10n/29 o desde tres colores y n/3 pertenece al corolario de la publicación y no se atribuye al teorema Lean."
            entry["related_lean"]="Main_VegaDegreeCriterion.AndrasfaiSparse"
        if k=="VQ04":entry["related_lean"]="Main_VegaDegreeDomainBoth.all_degree_weights"
        entries[k]=entry
    return dict(locator_revision=2,cases=entries,objects=objects.found,
        provenance="La proposición, hipótesis, conclusión, demostración indicada y restricciones se cotejan con la fila primaria numerada. Las referencias enlazan miembros de archivo SHA-256 comprobados; al repetir se compara también el SHA-256 de los bytes comprimidos. Los pasajes recuperados por texto son localizadores y no certifican la validez de la demostración.")
def cases():
    d=run()
    assert d==json.loads(DATA.read_bytes())
    return d["cases"]
if __name__=="__main__":
    import sys
    d=run(full="--from-sources" in sys.argv)
    DATA.write_bytes((json.dumps(d,ensure_ascii=False,indent=2)+"\n").encode())
    print(len(d["cases"]),len(d["objects"]),sum("matching_primary_passage" in row for row in d["cases"].values()),
          sum("archived_publication" in row for row in d["cases"].values()),sum(row["public_theorem_mapping"] for row in d["cases"].values()))
