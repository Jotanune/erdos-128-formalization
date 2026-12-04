"""Distinguish degree-polytopes from selected-support restrictions."""
from pathlib import Path
from hashlib import sha256
import json
from census import OUT
from catalogue_root_profiles import proof_passages

CASES={
"SS01":("SU3",43,65,"C1=N(u) minus N(z)","Un par no adyacente domina todos los sitios originales. Las cinco clases construyen el homomorfismo del grafo completo."),
"SS02":("SU3",5,40,"EVERY optimal half","El argumento parte de una mitad óptima de energía positiva con a lo sumo tres tipos seleccionados; el número de sitios del grafo no está acotado."),
"SS03":("SU4",23,34,"isolate","El aislado seleccionado es un solo sitio, y el resto de la ocupación induce un bipartito completo no trivial."),
"SS04":("SU4",35,72,"one edge plus two isolates","Eliminación de los demás inducidos sin triángulos sobre los cuatro originales seleccionados."),
"SS05":("SU6",5,13,"P4 plus one isolate","Cinco formas supervivientes al seleccionar exactamente cinco originales. No se afirma que todas sean realizables."),
"SS06":("SU13",5,22,"sqrt(1/4-xL^2)","El complemento de la misma ocupación suministra el presupuesto común de varianza."),
"SS07":("SU14",5,31,"sqrt(beta/(beta+sigma))","La reparación cuantitativa exige una ocupación óptima. El corolario 1/400 conserva las guardas estrictas sobre el exceso y la holgura."),
"SS08":("SU14",32,50,"2E(g)>=2beta","Precios acumulados sobre una misma cobertura de toda la masa libre del complemento. La multiplicidad dos refuerza el conteo."),
"SS09":("SU17",13,20,"g(L)<=q0","La transferencia efectivamente admisible excluye una masa libre superior al nivel cuando ese nivel queda por debajo de la masa del donante."),
"SS10":("SU8",27,49,"(theta-A)*(theta-B)+(theta-C)*(theta-D)","Identidad de forma para dos componentes bipartitas completas sin aislados, y requisito consiguiente sobre la densidad más la desviación."),
"SS11":("SU15",5,39,"(theta-U)(theta-V)+(theta-W)(theta-Z)","Seis tipos seleccionados inducen un grafo conexo. La excepción a la cobertura por dominación total es el camino P6, con su término positivo cd."),
"SS12":("SUFP",94,175,"todo par no adyacente es el par de extremos de un P4 inducido","El ahorro por fusión sobre un soporte mínimo produce un margen cuantitativo en la masa de caminos inducidos."),
"VQ01":("RIG11P",22,43,"19/56","Promedio contra el vector positivo regularizador de cada variante de Vega. El piso se impone sobre las clases presentes."),
"VQ02":("RIG13",54,70,"Los coeficientes θ_j","La inversa de la matriz reconstruye el símplex de grados antes del recorte por el ortante. La cara de holgura cero tiene un único peso."),
"VQ03":("RIG13",36,52,"todos los pares","Interpolación de las mitades sobre los vértices del politopo. La condición controla todos los términos polares, incluidos los no diagonales."),
"VQ05":("RIG11P",148,172,"17/1024","Las dos variantes de doce tipos con piso 11/32 están forzadas al peso regular. Los perfiles suministran una cota alcanzable, no un mínimo certificado."),
"VQ06":("RIG13",54,92,"27/1444","En las cuatro variantes de Vega de parámetro dos los politopos recortados y sus perfiles suministran cotas que requieren grado mínimo de 13/38."),
"VQ07":("RIG11",5,14,"11n/32","Corolario del criterio 13n/38 por 11/32>13/38. Conserva su propia prueba archivada para los pesos de grado más alto."),
"VQ08":("RIG13",5,20,"e_G(S)≤n²/50","Enunciado para todos los órdenes, incluido el caso impar, del criterio de grado mínimo."),
}

def degree_scopes():
    cards=json.loads((OUT/"build/catalogue-claim-cards.json").read_bytes())["cards"]
    items=proof_passages(cards,CASES)
    rec=json.loads((OUT/"build/catalogue-vega-degree.json").read_bytes())
    for k,item in items.items():
        if k.startswith("SS"):
            item["disposition"]="restricción del soporte seleccionado por una mitad óptima con prueba histórica localizada"
        elif k=="VQ02":
            item.update(disposition="símplex regularizador de la sección de grado mínimo, con cara límite archivada",article="main",tex_anchor="sec:vega-degree")
            item["location_note"]+=" La sección pública demuestra el caso s>0; para s=0 la fuente incluye por separado el peso regular."
        elif k=="VQ05":
            item["disposition"]="caso auxiliar con pesos regulares en una cara más estrecha"
        else:
            item.update(disposition="ubicación identificada",article="main",tex_anchor="sec:vega-degree",
                        public_theorem_mapping=True,exact_check="build/catalogue-vega-degree.json",polar_pairs=rec["total_pairs"])
            item["location_note"]+=" El criterio ordinario de grado mínimo está formalizado en Main_VegaDegreeCriterion a partir de las tres entradas publicadas registradas."
            if k == "VQ01":
                item.update(public_theorem_mapping=False,disposition="estimación de grado en el artículo, con igualdad adicional en la fuente")
                item["location_note"]+=" La caracterización de igualdad se obtiene del promedio con todos los coeficientes positivos y consta en la fuente histórica."

    items["SS08"]["multiplicity_argument"]="La igualdad de doble conteo suma, en cada sitio v, el producto no negativo de masa libre y grado libre con coeficiente igual al número de raíces de T adyacentes a v. Si ese número es al menos dos en todo el soporte libre, la suma es al menos cuatro veces E(g). Corresponde al mismo g en ambos lados."
    return items
