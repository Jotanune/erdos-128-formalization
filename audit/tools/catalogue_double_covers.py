"""Identify the geometrically different cases in the six-independent double cover."""
import json
from hashlib import sha256
from pathlib import Path
from census import OUT
from catalogue_selected_support import archived

# Each range is the actual proof/statement for this named claim, not the table of contents.
CASES={
200:("M2BASE",67,81,"alpha(W)<=d","Restitución a un núcleo binario por maximalidad esencial y regularidad d, sin restringir d a un tercio."),
201:("M2GEO",20,32,"cada grado de K6","Normalización de las quince masas en el politopo de emparejamientos perfectos de seis índices."),
202:("M2GEO",35,57,"K(F) tiene tres colores","Recíproco tricolor en términos de triángulos, cuadrados y grado máximo del conjunto de parejas ausentes."),
203:("M2TRI",15,45,"phi(u)>=phi(v)","Precios y tramos de empate en las tres clases de una coloración medible que realiza el grado prescrito."),
205:("M2GEO",67,87,"kappa_QR=q+r-alpha_QR","Presupuestos κ para un hub positivo y las parejas en su triple."),
206:("M2GEO",89,116,"(p*kappa_QR-q*kappa_PR-r*kappa_PQ)/2","Identidad exacta de energía de las tres partes del mismo bloque."),
208:("M2TH",13,35,"kappa_QR=r","Saturación del precio de la tercera pareja bajo dos guardas estrictas, sin suponer existencia de un transporte óptimo."),
209:("M2TH",103,123,"perfect matchings","Suma de los mínimos por bloque en quince emparejamientos y rama con dos masas menores iguales."),
210:("M2STR",38,65,"todas sus masas","Estratificación de las masas realizables en la cara del politopo de seis índices."),
212:("M2FACR",9,25,"prisma","Clasificación de la faceta triangular saturada con soporte positivo indicado."),
213:("M2FAC",7,20,"kappa_QR>0","Precios positivos obligatorios en la alternativa de soporte completo."),
214:("M2WH",7,16,"complemento de un C5","Rueda de diez celdas y alternativa tricolor cuando falta una celda."),
217:("M2P73",95,123,"q[p(q+b-x1)-b(p+b)]","Incompatibilidad de dos órdenes de las masas en el soporte cuyo complemento es un camino de seis índices."),
219:("M2C77",62,86,"once celdas positivas","Imposibilidad del soporte de once celdas cuyo complemento son dos caminos disjuntos."),
220:("M2SUM",11,24,"prisma F9","Clasificación del soporte total de la cobertura dada con sus seis índices, incluidas las repeticiones."),
221:("M2SG",9,23,"beta(W)<=B","Cota del prisma de nueve celdas, que entra en el teorema del tercio para grafones."),
222:("M2SUM",89,112,"eta2>0","Ventana con seis independientes casi máximos y defecto de doble incidencia; su cuantificador es existencial."),
}

def double_covers():
    cards=json.loads((OUT/"build/catalogue-claim-cards.json").read_bytes())["cards"]
    out={}
    for n,(identifier,a,b,marker,scope) in CASES.items():
        key=f"M{n}"
        c=cards["checkpoint/"+key]
        r=next(f for f in c["listed_sources"] if f["id"]==identifier)
        lines=archived(r["lote"],r["ruta"],r["sha256"],r["bytes"])
        passage="\n".join(s for line,s in lines if a<=line<=b)
        assert marker.casefold() in passage.casefold(),key
        f=c["statement_fields"]
        disposition="lema del expediente de cobertura doble con alcance primario cotejado"
        v=dict(disposition=disposition,primary_member=r["ruta"],primary_archive=r["lote"],primary_sha256=r["sha256"],
               first_line=a,last_line=b,primary_excerpt=passage[:2100],primary_passage_sha256=sha256(passage.encode()).hexdigest(),
               mathematical_marker=marker,historical_universe=f["universo"],historical_hypotheses=f["hipotesis"],
               historical_statement=f["consecuencia"],historical_restrictions=f["limitaciones"],same_graphon=True,
               location_note=scope,public_theorem_mapping=False,new_proof_validation=False)
        if n in (221,222):
            local={}
            for lang in ("en","es"):
                p=OUT/"companions/companion_02_rigidity"/lang/f"rigidity_{lang}.tex"
                text=p.read_text("utf8").splitlines()
                hits=[(i,x) for i,x in enumerate(text,1) if "23/1152" in x and "1151/57600" in x]
                assert hits
                i,x=hits[0]
                local[lang]=dict(file=p.relative_to(OUT).as_posix(),line=i,paragraph_sha256=sha256(x.encode()).hexdigest())
            v.update(disposition="caso del teorema del tercio con antecedentes específicos conservados",
                     article="rigidity",primary_bilingual_paragraph=local)
            v["location_note"]+=" El artículo de rigidez enuncia el teorema general con las guardas de grado e independencia; la prueba archivada desglosa las guardas adicionales de los seis independientes."
        out[key]=v
    return out
