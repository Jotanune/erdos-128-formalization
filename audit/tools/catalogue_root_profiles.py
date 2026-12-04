"""Cross-check the archived root profile lemmas in their constructive proof sections."""
from hashlib import sha256
import json
from census import OUT
from catalogue_selected_support import archived

# Each source is selected from the printed source list for the individual record.
# Markers locate the physical identity, extremizer, or counterexample in its proof.
SPECS = {
"NK03":("NC7",44,69,"esencialmente disjuntos","Completación binaria medible de soportes de incidencia con dominación casi por todas partes y la guarda estricta o su alternativa sobre triples."),
"NK04":("NC7",64,70,"3K2 con seis pesos1/6","Tres aristas forman un contraejemplo en la cara del tercio para esta operación de completación."),
"NK05":("NC7B",20,35,"A menos S_v","La saturación finita conserva el bloque exterior y la independencia máxima. Puede cambiar los grados de las columnas."),
"NK06":("NC7B",37,48,"a/3<mu(S_v)<2a/3","El intervalo abierto exige una fila no aislada tras saturar por incidencias. La unicidad del aislado requiere minimalidad global."),
"NK08":("NC8A",5,17,"a>1/4","El suelo pesa estrictamente más que un cuarto bajo la guarda del tercio, sin supuestos sobre la cantidad de tipos."),
"NK09":("NC8A",19,45,"mu(T_B)<=b","Se hereda independencia igual a la masa de B antes de normalizar. El límite sobre T_B requiere b≤2a/3."),
"NK12":("NC8C",24,55,"a*(1/3-theta)/(1-theta)","Masa estricta de raíces con capacidad sobrante, para θ<1/3 y a>1/4."),
"NK13":("NC8C",57,85,"lambda*m-sum","Umbral dual de precios en una estrella fijada, con el mismo perfil exterior y admisión de empates."),
"NK15":("NC8D",7,65,"Se usó k>=4","Independencia exacta del modelo de todos los k-subconjuntos: el conteo circular y la comparación binomial sólo precisan k≥4. La barrera de estrellas necesita k≥18."),
"NK16":("NC8D",66,105,"2*(4k-1)^2*(3k-1)","Para k≥18 todas las estrellas superan el objetivo. La mitad uniforme exterior de ese mismo modelo cuesta menos de 1/50."),
"NK18":("NC9",17,41,"ell*(D(s))_+","Restitución a una sola pareja desde la misma fuente q y optimización afín en un intervalo cerrado."),
"NK19":("NC9",92,100,"(t-w_u)*D(s)>=beta(G)-E_H(q)>0","El exceso y el signo del precio son necesarios cuando el grafo original supera el umbral y la fuente es barata."),
"NK20":("NC9",62,84,"sum k_u min(0,D_u+lambda)","Los receptores comparten un solo presupuesto residual, incluidos R=0 y empates."),
"NK21":("NC9B",5,55,"D_G(v)*ex(q)","Unión exacta de las cajas al variar la redistribución, con cota de admisión por el grado del original."),
"NK22":("NC9C",7,70,"el MISMO valor","Entre todas las fuentes bajo una cota fija, basta un receptor para levantar el mismo f. La existencia de una restitución barata sigue abierta."),
"NK23":("NC9B",67,89,"beta(H_mu)=0","Cara de precio igual al tercio en el grafo de Möbius de orden ocho. El retorno sigue pagando 1/64."),
"NK24":("NC9",102,116,"COMO IMPLICACIÓN DE LOS DOS LEMAS","Las dos guardas son exhaustivas. La construcción en la rama baja y la cota de los núcleos con todas las filas altas siguen como dos antecedentes abiertos."),
"NK25":("NC9D",7,48,"sqrt{Delta*(1/a+1/b)}","Dos fuentes complementarias de la misma fusión y un solo contraste original de grados."),
"NK26":("NC9D",51,96,"b*d-(b-gamma)*g+tau_f","Identidad de asimetría con el término de precio y con la varianza global. La regularidad no anula el precio seleccionado."),
"NK28":("NC8O",13,26,"las ÚNICAS aristas","Las clases elegidas son de gemelos globales. La única interacción es entre las dos partes privadas."),
"NK29":("NC8O",27,46,"CUT-ID","Multiafinidad en ambos recortes y en las ocupaciones de vecinos para un patrón de dos raíces."),
"NK30":("NC8O",48,96,"sum_V beta_v+sum_i(theta_i)_+-tau","Reducción exacta del bloque privado de cada una de las cuatro fases a corte mínimo. La maximización se limita al patrón elegido."),
"NK32":("NC8O",93,113,"g<=rho*(1/2-a)+e_X-e_A","Presupuesto sobre el mismo corte máximo. La existencia de una fase que exceda Cmax−M1 queda abierta."),
"NK33":("NC8P",5,28,"[(1/2-h)/(1-a-h)]^2","El subbloque aislado no tiene cruces con el resto de la orilla. Si h≥1/2 ya hay media masa independiente."),
"NK35":("NC8P",70,95,"-lambda*(1-lambda)*E(qbar)","La compra necesita una sola mitad residual y conserva el descuento del complemento."),
"NK37":("NC8EO",5,90,"E_G(f)<=s*(C-delta)","Recorte recíproco con piso de todas las filas incidentes y capacidad C s≤ρ p₀."),
"NK39":("NC8F",21,70,"sum_C W_C*T_b(W_C,D_C)<=1-a","El presupuesto agregado tras optimizar cada clase da una condición suficiente. Superarlo no demuestra que fallen todas las estrellas."),
"NK40":("NC8F",72,85,"sqrt(m0^2+4z)","Mínimo escalar explícito con el tope de masa de la clase. Requiere b≤m²."),
"NK41":("NC8GO",7,77,"CLIPPED-CAP","Se corrige el doble conteo con 1−a−z>0. El recorte admite filas de precio cero."),
"NK43":("NC8H",31,57,"M1-p0*(z-z2)","Identidades simultáneas de dos momentos para filas y clases del mismo grafo. Las cotas suplementarias de z₂ requieren la guarda respectiva."),
"NK44":("NC8H",76,94,"q_C*ell_C+q_C*m0*r_C-q_C^2*r_C^2","El mínimo se consigue en uno de los dos extremos del recorte de una clase factible. La fórmula cuadrática requiere que el extremo sature capacidad."),
"NK46":("NC8H",121,140,"Var_Q(r)","El término de varianza del promedio exige un precio común en las clases con guarda de saturación."),
"NK48":("NC8I",29,56,"Q_C+Pi_C-S_C+Omega_C","Cada raíz recibe una mitad física. Los dos términos de reparación tienen signo libre y las clases vacías usan la alternativa uniforme."),
"NK49":("NC8I",58,98,"bar(Pi)-bar(S)+bar(Omega)","Media de energías y de ocupaciones de la misma distribución de mitades reparadas, sin identificar energía del promedio y promedio de energía."),
"NK50":("NC8I",99,140,"sqrt(Delta*Var_w(k))","Comparación con un máximo corte y una sola covarianza. La especialización al tercio conserva términos de reparación."),
"NK53":("NC8K",36,65,"quiebres en las masas acumuladas","El precio incorpora el contraste de grados original. La concavidad por tramos permite minimizar en extremos y quiebres, también con precios negativos."),
"NK56":("NC8L",86,136,"max{Phi_C(0),Phi_C(W)}","Las dos fases deterministas maximizan el peso del corte del patrón de masa libre. Control físico de Clebsch con 391/3125."),
"NK57":("NC8M",34,50,"NEIGHBOR-AVERAGE","Se promedian cortes que seleccionan vecindarios completos en la misma instancia; no se exige masa mitad."),
"NK58":("NC8M",51,84,"2*e_A^2/(a*m)","El campo combinado conserva un único error lineal y un coste cuadrático positivo del grado."),
"NK65":("NC7M",3,16,"b>=19/300","El primer momento inferior de filas por debajo de a/2 se aplica con las guardas numéricas originales de cada cara."),
"NK66":("NC8GO",80,92,"z>1-a-(a*rho+J)/Cstar","Déficit necesario al combinar simultáneamente coste y capacidad. Su cota inferior puede ser negativa."),
}

def proof_passages(cards,specs):
    checked={}
    for key,(identifier,a,b,marker,note) in specs.items():
        card=cards["checkpoint/"+key]
        f=card["statement_fields"]
        ref=next(r for r in card["listed_sources"] if r["id"]==identifier)
        body="\n".join(s for ln,s in archived(ref["lote"],ref["ruta"],ref["sha256"],ref["bytes"]) if a<=ln<=b)
        assert marker.casefold() in body.casefold(),(key,marker)
        checked[key]=dict(primary_member=ref["ruta"],primary_archive=ref["lote"],primary_sha256=ref["sha256"],
           primary_line_range=[a,b],primary_passage_sha256=sha256(body.encode()).hexdigest(),
           primary_excerpt=body[:2400],mathematical_marker=marker,historical_universe=f["universo"],
           historical_hypotheses=f["hipotesis"],historical_statement=f["consecuencia"],
           historical_restrictions=f["limitaciones"],historical_receipt_status=f["estado"],
           public_theorem_mapping=False,new_proof_validation=False,location_note=note)
    return checked

def root_profiles():
    cards=json.loads((OUT/"build/catalogue-claim-cards.json").read_bytes())["cards"]
    items=proof_passages(cards,SPECS)
    for k,item in items.items():
        if k in {"NK04","NK16","NK23"}:
            st="barrera o control adverso de la construcción de raíces indicada"
        elif k in {"NK24","NK32"}:
            st="implicación de raíces con activación estructural abierta"
        else:
            st="lema sobre la construcción de raíces con hipótesis cotejadas"
        item["disposition"]=st
    return items
