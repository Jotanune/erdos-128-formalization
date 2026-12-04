"""Resolve specific private dispositions against the full primary statement and its review status."""
from pathlib import Path
import json
from census import OUT, MON, sha

# Each note records the specific outstanding step for this statement.
REVIEW = {
    "IP07-D1": "Control del déficit de grado y paso de la alternativa estructural al grafón completado sin imponer independencia un tercio.",
    "IP26-D1": "Construir una misma ley de ocupaciones con todos los marginales y la cota cúbica, incluidos los extremos y pesos reales.",
    "IP43-D1": "Revisar el catálogo de hosts de rango ocho, la exhaustividad y la aplicación del modelo excepcional.",
    "IP45-D1": "Auditar la reducción binaria bajo la restricción de tres autovalores positivos.",
    "IP45-D2": "Auditar el paso del operador integral ponderado a las clases gemelas para pesos de arista generales.",
    "IP45-D3": "Comprobar el argumento de compacidad y el margen cuantitativo del tercer autovalor partiendo del lema anterior.",
    "IP50-D1": "Comprobar el host excepcional de rango nueve en todo el símplex y el levantamiento de la mitad.",
    "IP50-D2": "Revisar además la continuidad del coste de edición y el transporte de la mitad en la ventana aproximada.",
    "IP53-D1": "Auditar la reducción a la isla de dos pasos cuando no hay pentágonos, incluidos los grafos con cuadrados.",
    "IP53-D2": "Verificar que el borrado de coste mínimo y la restauración de incidencias pagan el mismo selector.",
    "IP53-D3": "Comprobar la normalización tras retirar el transversal de sitios y la reposición de la cuota en el original.",
}

def queued_records():
    folder = OUT.parent/"Investigacion_Posterior"
    audit = folder/"AUDITORIA_CONSOLIDACION/enunciados.json"
    archived = {r["id"]:r for r in json.loads(audit.read_text(encoding="utf-8-sig"))}
    master = {r["id"]:r for r in json.loads((MON/"01_INDICE_MAESTRO/TODOS_LOS_RESULTADOS.json").read_text(encoding="utf-8-sig"))["records"]}
    rows={}
    for key,scope in REVIEW.items():
        a=archived[key]
        canonical=master["HISTPOST-"+key]
        path=folder/a["ruta"]
        assert path.parent==folder and sha(path)==a["sha256"]
        full=path.read_text(encoding="utf-8-sig")
        statement=a["texto_declarado_con_desarrollo_si_no_hay_corte"]
        assert statement==canonical["enunciado"] and a["estado"]==canonical["estado"]
        assert full.splitlines()[a["linea"]-1].strip()==statement.splitlines()[0].strip()
        assert a["estado"] in {"DEMOSTRADO-SIN-VERIFICAR","CONDICIONAL"}
        rows[canonical["id"]]=dict(disposition="reservada en la cola privada",primary_document="Investigacion_Posterior/"+path.name,primary_sha256=a["sha256"],primary_line=a["linea"],location_note=scope,audit_record_sha256=sha(audit),historical_premises=a["premisas_del_argumento"],historical_review=a["obligacion"])
    for k,j in (("MONEST-IP53-SIN-C5","IP53-D1"),("MONEST-IP53-EDICION","IP53-D2")):
        r=master[k];base=rows["HISTPOST-"+j]
        assert r["estado"]=="NEEDS_INDEPENDENT_REVIEW"
        assert any(p["sha256"]==base["primary_sha256"] for p in r["fuentes"])
        assert "1/85" in r["enunciado"]
        rows[k]={**base,"related_review_record":"HISTPOST-"+j}
    # These are explicit questions in the deposited dependency graph. This
    # pins their historical status without asserting a new impossibility.
    nodes_path=folder/"AUDITORIA_CONSOLIDACION/nodos.json"
    nodes=json.loads(nodes_path.read_text(encoding="utf-8-sig"))
    node_hash=sha(nodes_path)
    for name in ("PIEZAS","FGTR","REG","CARA","CORTE","ESPECTRO","PENDIENTE-ANCLA","FLUJO-DE-SIGNOS",
                 "FLUJO-EN-FRANJA","PRESUPUESTO-RESERVA","CORTE-CAMINOS"):
        key="OBL-"+name
        node=nodes[key]
        item=master["MONEST-"+key]
        assert node["id"]==key and node["estado"]=="ABIERTO" and item["estado"]=="OPEN"
        assert node["nombre"]==item["enunciado"] and any(ref["sha256"]==node_hash for ref in item["fuentes"])
        rows[item["id"]]=dict(disposition="pregunta explícita en la fuente",primary_document="Investigacion_Posterior/AUDITORIA_CONSOLIDACION/nodos.json",
                              primary_sha256=node_hash,source_object=key, historical_question=node["nombre"],
                              location_note=node.get("obligacion",node["nombre"]))
    return rows
