"""Cross the finite and weighted Grötzsch case cards with their original proofs."""
import json
from hashlib import sha256
from census import OUT
from catalogue_root_profiles import proof_passages

SPECS={
"GR01":("GRANT",19,28,"Los independientes maximales son exactamente","La clasificación enumera los independientes maximales por inclusión sobre el grafo etiquetado de once sitios."),
"GR02":("GRANT",29,42,"c_i=1/5-z+rho_(i-2)+rho_(i+2)","Las identidades de las capacidades combinadas y la cota del ápice exigen independencia a lo sumo dos quintos."),
"GR03":("GRANT",44,56,"c_i*r-q_i*min(q_j,r)","Cada perfil tiene un par de tipos combinados fijado. El tope del ápice es necesario para la factibilidad expresada."),
"GR04":("GRANT",58,64,"homomorfismo del grafo restante a A3","Dos caras distintas de la capacidad, por ápice nulo o una base nula; el expediente emplea respectivamente C5 o el grafo de Andrásfai de orden ocho."),
"GR06":("GRMYC",13,103,"(10-2sqrt(6))/25","El teorema supone que la base admite media masa barata para todas sus ponderaciones. Paga el coste de intercambio al pasar al grafo de Mycielski."),
"GR07":("GRTODO",17,49,"Las243 palabras ternarias","La reducción usa acciones del grupo diédrico y distingue las dos bandas cerradas de masa del centro, incluidas las fronteras."),
"GR08":("GRTODO",3,16,"f_i f_j<=1/50","Los once sitios de Grötzsch forman un soporte cubierto por el resultado general del compañero de inercia sobre pesos en grafos de hasta once vértices."),
"GR09":("GRHOM",5,20,"W_v=sum_(phi(u)=v) w_u","Los pesos se empujan por las fibras del homomorfismo y las ocupaciones se levantan proporcionalmente; las fibras vacías reciben ocupación cero."),
"GR10":("GRHOM",21,34,"M(H)->M(C5)=Grötzsch","La extensión del homomorfismo envía las sombras a las sombras correspondientes y el ápice al ápice. Se aplica la cota en soporte de once seguida del levantamiento."),
"GR11":("GRSOS",39,62,"(3z/5)[(4-3z)/15-h]","Los diez perfiles recortados de esta región cuentan con un ahorro que absorbe la reparación bajo las restricciones simultáneas de h, z e independencia."),
"GR12":("GRNEG",5,29,"25/1296","El argumento de la cara de los cinco C no positivos contiene una cota cuantitativa más fuerte para ápice al menos un doceavo."),
"F02":("ORD21",13,37,"1.337.848","Familias diferentes de máscaras sobre las mismas filas catalogadas de orden dieciocho; la exhaustividad global de las clases es entrada externa."),
"F03":("ORD21",13,38,"e_H(T) + |A ∩ T| ≤ 8","El presupuesto de cinco marcas es entero y cabe en una de las dos orillas de nueve sitios. El catálogo completo se usa para la cuantificación en H."),
"F04":("ORD21",37,53,"29δ≥203>200=10n","Para orden veinte se bifurca por el grado mínimo; la extensión a veintiuno usa el convenio de parte entera inferior. La cobertura de orden dieciocho proviene de un catálogo externo."),
"F05":("ORD21",55,65,"48.620","Control finito sobre seis marcas que contienen cuatro aristas; no es una obstrucción con marcas independientes."),
"F06":("ORD21",67,77,"e_H(T)+sum_{v∈T}p(v)≤9","Complejidad de las marcas enteras y rama con independencia ordinaria a lo sumo ocho. La mejora por integridad no se traslada a penalizaciones reales."),
"F07":("GRADO11",21,35,"todas las filas","Caso ponderado a un tercio para cada plantilla Vega fijada. Se distingue el alcance histórico del cotejo actual de las 29 identidades y de las compras pendientes."),
"F08":("GRADO11",36,44,"blowup propio","La transferencia ordinaria exige un tercio estricto para obtener un blow-up propio. Depende de la clasificación, el teorema para Andrásfai y la cobertura regional de las variantes Vega."),
"F09":("GRADO11",36,48,"δ(G)≤n/3","El pasaje de los pesos reales con todos los grados estrictos a un contraejemplo ordinario usa aproximaciones racionales y blow-ups pares. Es una consecuencia condicional de la instancia ordinaria estricta."),
"F10":("BRANDT",50,65,"the three","La completación incorpora los pares sin vecino común. Tres vecindarios disjuntos en torno a un triángulo nuevo contradicen el piso de un tercio sobre todos los sitios."),
"F11":("BRANDT",64,78,"every independent set of mass greater than 1/3","Los independientes de masa estrictamente mayor que un tercio se preservan. Para la igualdad exacta de las independencias, una vecindad permite tratar el caso de frontera."),
"F12":("BRANDT",82,109,"injective","La obstrucción del teorema de Brandt de orden nueve desciende del blow-up por inyectividad. Su aparición es como subgrafo, con las aristas que exige el teorema."),
}

def grotzsch_cases():
    cards=json.loads((OUT/"build/catalogue-claim-cards.json").read_bytes())["cards"]
    items=proof_passages(cards,SPECS)
    for k,item in items.items():
        item["disposition"]="resultado histórico con guarda de plantilla o de catálogo explícita"
        if k in {"GR04","GR08","GR09","GR10"}:
            anchors=("at most eleven vertices satisfies","hasta once vértices satisface") if k!="GR09" else ("aggregate the capacities by fibres","agreguemos las capacidades por fibras")
            locations={}
            for lang,needle in zip(("en","es"),anchors):
                p=OUT/"companions/companion_03_inertia_structure"/lang/("inertia_"+lang+".tex")
                occurrences=[(i,x) for i,x in enumerate(p.read_text("utf8").splitlines(),1) if needle in x]
                assert occurrences,(lang,k)
                j,x=occurrences[0]
                locations[lang]=dict(path=p.relative_to(OUT).as_posix(),line=j,paragraph_sha256=sha256(x.encode()).hexdigest())
            item.update(disposition="consecuencia explícita de un resultado del artículo",public_theorem_mapping=True,article="inertia",locations=locations)
        if k in ("F07","F08","F09"):
            item.update(disposition="extensión histórica con verificaciones parciales delimitadas en el artículo",
                article="main",tex_anchor="sec:vega-degree",replayed_ledger="build/catalogue-degree-third.json")
    return items
