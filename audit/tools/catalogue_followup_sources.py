"""Cross the declared results of the follow-up manuscripts against pinned source lines,
their proof contexts and the original review at the level of each declaration.
"""
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import json
import re
from census import OUT
from catalogue_review_records import INDEX, reference

# Individual decisions. Whole-section statuses and activation of a conditional
# premise have no bearing on the proof status of the rest of the publication.
SCOPES = {
 "IP02-D1":"restitución en una componente fuerte cíclica de seis tipos de masa suficiente",
 "IP03-D1":"tres colores y piso de grado 1/3; la independencia no se fija en 1/3",
 "IP04-D1":"dos defectos simultáneamente pequeños, de grado y tricoloración, con constante cualitativa",
 "IP12-D1":"precio de la compra sobre una raíz y una ocupación inductiva simultáneas",
 "IP12-D2":"flujo dirigido con las capacidades receptoras de la parte positiva de la orilla",
 "IP13-D1":"flujo en el representante de soporte mínimo con tres desempates sucesivos",
 "IP13-D2":"crédito por flujo y suma de cuadrados sobre el mismo conjunto de aristas",
 "IP22-D1":"retirada que controla la energía pura para una cuota variable",
 "IP22-D3":"completación de una unión medida de dos independientes",
 "IP25-D1":"defecto aditivo de cobertura para una familia fija de independientes y probabilidades",
 "IP51-D1":"reparación interior conservando dos campos prescritos y usando cuatro modos negativos",
 "IP58-D1":"extracción de un inducido con grado mínimo de un original con exceso",
 "IP60-D1":"norma de soporte de las diez orientaciones pentagonales",
 "IP60-D2":"descuento de varianza del campo de precios sobre piezas pentagonales",
 "IP60-D3":"varianza de una reserva pentagonal en un mínimo de soporte",
 "IP61-D1":"cuentas de varianza y orientación de un camino en una pieza",
 "IP61-D2":"ley centrada de dos pentágonos de masa arbitraria",
 "IP62-D1":"reparto exacto de cuotas en hasta tres aristas o pentágonos",
 "IP62-D2":"obstrucción simultánea a imponer cuota por pieza y baricentro por sitio",
 "IP63-D1":"baricentro físico mediante un traslado que puede romper cuotas individuales",
 "IP63-D2":"reincorporación de una reserva de hasta tres piezas con un solo precio lineal",
 "IP64-D1":"piso para leyes independientes entre los grupos y centradas en cada sitio",
 "IP65-D1":"orientación sincronizada con cuota fijada en cada pareja",
 "IP66-D1":"piso de un emparejamiento concreto de 32 parejas y cambio de emparejamiento",
 "IP67-D1":"orillas de una bipartición en el grafo de interacción de las parejas",
 "IP68-D1":"dos compras por los grupos de una descomposición fijada",
 "IP68-D2":"retorno al grafo de interacción sin triángulos con error de masas cuadráticas",
 "IP70-D1":"envolvente de la compra pura en el grafo residual",
 "IP71-D1":"campo de precio simultáneo para todas las compras de una misma cuota",
 "IP72-D1":"selección simultánea de masa y precio con umbral fijado",
 "IP73-D1":"signos de Bernstein condicionados por las hipótesis analíticas de la raíz",
 "IP74-D1":"techo de bipartización suficiente para el objetivo 1/50",
 "IP75-D1":"extracción de un inducido con todos sus cortes expansores tras renormalizar",
}
# Relations to public results that require a separate comparison of hypotheses.
REVIEW={"IP03-D1","IP04-D1","IP51-D1","IP58-D1","IP75-D1"}
PUBLIC={
 "IP61-D2":("inertia", "companions/companion_03_inertia_structure", "inertia",
            "Each root edge meets its budget","Cada arista de la raíz respeta",
            "Especializar el bosque a dos piezas. Cada cuota es media pieza y el signo común centra cada sitio. Las masas p=5r, p'=5r' dan 4pp'/100=rr'."),
 "IP74-D1":("main","main_paper","main","both $3/100$ and $P_0/6$","tanto $3/100$ como $P_0/6$",
            "El argumento público exige i>3/100 en todo contraejemplo estricto. Como 103²<33·18², se tiene 9(31−3√33)/4150<3/100. Por contraposición se obtiene el umbral histórico.")
}

@lru_cache(maxsize=32)
def load_json(p):
    return json.loads(Path(p).read_bytes())

def squash(s):
    return " ".join(s.split())

def locate_paragraph(main, prefix, en, es):
    out={}
    for lang,marker in (("en",en),("es",es)):
        p=OUT/main/lang/(prefix+"_"+lang+".tex")
        lines=p.read_text("utf-8").splitlines()
        hits=[(i,s) for i,s in enumerate(lines,1) if marker in s]
        if len(hits)!=1:
            return {}
        i,s=hits[0]
        out[lang]=dict(file=p.relative_to(OUT).as_posix(),line=i,
            paragraph_sha256=sha256(s.encode()).hexdigest())
    return out

def followup_results():
    data=load_json(INDEX)["records"]
    outputs={}
    for r in data:
        if not r["id"].startswith("HISTPOST-"): continue
        key=r["id"].removeprefix("HISTPOST-")
        if key not in SCOPES: continue
        refs={Path(x["path"]).name:x for f in r["fuentes"] if (x:=reference(f))}
        declarations=load_json(refs["enunciados.json"]["path"])
        decl=next(d for d in declarations if d["id"]==key)
        node=load_json(refs["nodos.json"]["path"])[decl["seccion"]]
        source=refs[Path(decl["ruta"]).name]
        assert source["sha256"]==node["sha256"]==decl["sha256"],key
        p=Path(source["path"])
        raw=p.read_text("utf-8-sig"); lines=raw.splitlines()
        body=decl["texto_declarado_con_desarrollo_si_no_hay_corte"]
        assert squash(body)==squash(r["enunciado"]),key
        assert squash(body) in squash(raw),key
        assert squash(node["contexto_y_demostracion_en_la_fuente"]) in squash(raw),key
        start=decl["linea"]-1
        assert isinstance(start,int) and start>=0 and start<len(lines),(key,start)
        # Multiple labelled results may share the same input manuscript. Preserve
        # the exact start from its original individual declaration index.
        assert squash(body) in squash("\n".join(lines[max(0,start-1):])),key
        assert decl["estado"]==r["estado"] and decl["obligacion"]==r["limitaciones"],key
        dest=dict(primary_document=str(p),primary_sha256=source["sha256"],first_line=start+1,
            proposition_sha256=sha256(squash(body).encode()).hexdigest(),
            historical_hypotheses=r["hipotesis"],historical_statement=body,
            documented_argument=decl["prueba_documentada"], individual_status=decl["estado"],
            section_status=node["estado"], scientific_scope=SCOPES[key], source_obligation=decl["obligacion"],
            primary_declaration_registry=refs["enunciados.json"],primary_proof_registry=refs["nodos.json"],
            scope_review=refs["DICTAMEN_DEPENDENCIAS.md"], individual_dependencies=decl["premisas_del_argumento"],
            section_dependencies=decl["premisas_de_seccion"],new_proof_validation=False)
        if key in PUBLIC:
            article,main,prefix,en,es,note=PUBLIC[key]
            if key=="IP74-D1":
                assert 103**2 < 33*18**2
            paragraphs=locate_paragraph(main,prefix,en,es)
            if paragraphs:
                dest.update(disposition="consecuencia explícita de un resultado del artículo",
                     article=article, primary_bilingual_paragraph=paragraphs,location_note=note)
        elif key in REVIEW:
            dest["location_note"]="La equivalencia con el texto público necesita un cotejo separado: "+SCOPES[key]+"."
        elif decl["estado"]=="CONDICIONAL":
            dest.update(disposition="aplicación histórica condicionada a una guarda explícita",
                location_note=SCOPES[key]+". La activación en el representante requerido queda sujeta a: "+decl["obligacion"])
        else:
            assert decl["estado"]=="DEMOSTRADO-VERIFICADO",key
            dest.update(disposition="resultado auxiliar de compra o transporte conservado en el archivo",
                location_note=SCOPES[key]+". La revisión histórica acota su aplicación: "+decl["obligacion"])
        outputs[r["id"]]=dest
    assert len(outputs)==len(SCOPES)
    return outputs

if __name__=="__main__":
    d=followup_results()
    print(len(d),"original declarations;",sum("disposition" in t for t in d.values()),"editorial decisions")
    print([k for k,t in d.items() if "disposition" not in t])
