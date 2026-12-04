"""Audit the archived transport/return protocols at the level of statements and guards.

The JSON below is addressed by object ID in the original mathematical dependency
graph. Each protocol is independently located in its cited primary manuscript by
line interval and a mathematical witness inside that interval.
"""
from functools import lru_cache
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import re
import unicodedata
from census import OUT
from catalogue_review_records import INDEX, reference


# Intervals specify distinct mathematical passages even for protocols in the same manuscript.
# A final zero denotes the end of the pinned manuscript.
SPEC = """
POL|27|40|arco
CAPT|41|50|extrema
PRECIO|41|50|compañera
HALL|51|71|solapamiento
CENTRO|72|81|radio
C5|72|81|triángulo
CLEBSCH|82|107|117/358
DIAGONAL|99|105|se simetriza
ESTRELLA|40|73|cuantil
CINCO-GIROS|88|97|pentágono
DEFECTO-ORDEN|74|87|17/100
PRECIOS-DE-RETORNO|40|73|precio
LIMITE-OWN|5|40|residual
ORDEN-PRECIOS|41|74|precio
DOS-VECINDADES|41|74|vecindades
PETERSEN-40|5|24|Petersen
PETERSEN-LP|25|55|ausentes
MARCADO-EXACTO|56|71|marcado
TESTIGO-17|72|79|17
CINCO-INDEPENDIENTES|80|95|independientes
X116-118|43|69|parámetros separados
RIGIDEZ-PESOS-P|12|42|pesos
RADIO-PETERSEN|3|69|Petersen
RETORNO-CON-PRECIO|70|94|precio
RETORNO-PLANO|5|35|estancamiento
BLOQUE-BIPARTITO|36|50|bipartito
HALL-CUOTA|51|63|Hall
SYLVESTER-OWN|64|93|Sylvester
SYLVESTER-CUOTAS|64|93|cuotas
CONTINUIDAD-Q|1|48|variación
COSTE-DIAGONAL|48|59|diagonal
RETORNO-UNILATERAL|60|94|residual
TESTIGO-RETORNO-12|60|94|13/864
PRECIO-GRADUAL|5|36|precio
RESERVA-MIXTA|37|58|reserva
CORTE-RESERVA|59|98|mediana
CORTE-GRADOS|59|98|grado
HALL-VECINDADES|5|15|transporte
ENVOLVENTE-VECINDADES|16|59|codegrado
MASA-EXTERIOR|16|59|exterior
RETORNO-VECINDADES|60|78|residual
OWN-PENTAGONAL|79|94|blow-up completo
17-FINITO|26|51|reserva
COTA-ARISTA-CUADRATICA|52|0|26361889
RESERVA-ESCALAR|34|0|reserva
FLUJO-DE-SIGNOS|35|53|signos
CONTRACCION-DE-SIGNOS|111|126|un único signo
LOTE-ANCLADO|127|145|paridades
COTA-UNION-RESERVA|1|0|26360918
SUFICIENCIA-EN-FRANJA|7|23|CF
RECORTE-BILATERAL|5|25|cola
TRANSPORTE-DEL-CORTE|12|25|masa
LOTE-DEL-SEGUNDO-CORTE|26|64|lote
INDEPENDIENTE-Y-PAREJAS|65|81|parejas
C5-CORTE-ANIDADO|82|110|pentágono
SEGUNDO-CORTE-BCL|115|0|reponderar
CAPACIDAD-LADO-MENOR|5|18|bloques
ISLA-OCHENTA|5|31|1/80
TRANSVERSAL-VEINTIUNO|5|31|1/21
RESERVA-POR-PARES|32|48|varianza
DESCUENTO-MISMA-RESERVA|49|67|reserva
DESCUENTO-MIXTO|68|0|varianza
RESIDUAL-SIN-PENTAGONOS|5|22|pentágonos
PRECIO-COMPLEMENTARIO|23|38|precio
SIGNO-COMUN|57|69|signo
CURVA-CLEBSCH|5|29|256
PIVOTES-LIBRES|30|51|cuota
CAMINOS-COLAS|52|0|caminos
CORTE-CAMINOS|52|0|precio
DOS-CORTES-PETERSEN|30|0|Petersen
CINCO-RETORNOS-REGULARES|18|55|V-T_j
PEGADO-DOS-MODELOS|3|29|interpolación
ESTRELLA-DE-PETERSEN|30|44|estrella
BOSQUE-DE-PETERSEN|45|57|bosque
BOSQUE-PENTAGONAL|5|28|pivote
CICLOS-PENTAGONALES|5|28|ciclo
COCIENTE-TF-PETERSEN|29|49|interacción
RETORNO-DE-CELDAS-15|78|0|celdas
PRECIO-DIFERENCIAL|5|25|exterior
MOMENTO-REGULAR|26|41|regular
RIGIDEZ-CODEGRADOS|42|0|gemelos
COBRO-CODEGRADOS|1|43|exterior
"""
# Public pointers are to exact bilingual paragraphs. The corresponding kernel
# conclusion is separately named; no historical grading is used as a Lean proof.
PUBLIC = {
    "PEGADO-DOS-MODELOS": (["Inertia_Pentagon"], ["For a uniform pentagon take","En el pentágono uniforme"]),
    "ESTRELLA-DE-PETERSEN": (["Inertia_PetersenStarHalf"],["For a star, let","En una estrella escribamos"]),
    "BOSQUE-DE-PETERSEN": (["Inertia_PetersenQuotient"],["permits any triangle-free interaction graph","cualquier grafo de interacción sin triángulos"]),
    "BOSQUE-PENTAGONAL": (["Inertia_PhysicalForest"],["maximum-mass root","masa máxima con pivote uniforme"]),
    "CICLOS-PENTAGONALES": (["Inertia_CycleTheorem"],["If a cut of the piece graph","Si un corte del grafo de piezas"]),
    "COCIENTE-TF-PETERSEN": (["Inertia_PetersenQuotient"],["permits any triangle-free interaction graph","cualquier grafo de interacción sin triángulos"]),
}
UNIVERSAL={"COTA-UNION-RESERVA":Fraction(26360918,10**9),"COTA-ARISTA-CUADRATICA":Fraction(26361889,10**9)}
# These overlap separate public topics; their precise relation still needs audit.
OPEN_COMPARISON={"RIGIDEZ-CODEGRADOS","X116-118","ISLA-OCHENTA"}
FINITE={"CLEBSCH","TESTIGO-17","TESTIGO-RETORNO-12","SYLVESTER-OWN","SYLVESTER-CUOTAS","MASA-EXTERIOR","CURVA-CLEBSCH","RETORNO-DE-CELDAS-15"}
DOC=OUT/"companions/companion_03_inertia_structure"


def norm(t):
    return "".join(c for c in unicodedata.normalize("NFKD",t).lower() if c.isalnum() or c=="/")


def public_refs(key):
    modules,needles=PUBLIC[key]
    bilingual={}
    for lang,needle in zip(("en","es"),needles):
        path=DOC/lang/("inertia_"+lang+".tex")
        lines=path.read_text(encoding="utf-8").splitlines()
        hits=[(i,s) for i,s in enumerate(lines,1) if needle in s]
        assert hits, (key,lang,needle)
        ln,line=hits[0]
        bilingual[lang]=dict(file=path.relative_to(OUT).as_posix(),line=ln,
                             paragraph_sha256=sha256(line.encode()).hexdigest())
    lean=[]
    for mod in modules:
        path=OUT/"lean_suite/receipts"/(mod+".json")
        rec=json.loads(path.read_bytes())
        assert rec["source"]==sha256((OUT/"lean_suite"/(mod+".lean")).read_bytes()).hexdigest()
        assert rec["olean"]==sha256((OUT/"lean_suite"/(mod+".olean")).read_bytes()).hexdigest()
        lean.append(dict(module=mod,source_sha256=rec["source"],olean_sha256=rec["olean"],receipt_sha256=sha256(path.read_bytes()).hexdigest()))
    return bilingual,lean


def arc_results():
    targets={k:(int(lo),int(hi),marker) for k,lo,hi,marker in (s.split("|") for s in SPEC.strip().splitlines())}
    records=json.loads(INDEX.read_text(encoding="utf-8-sig"))["records"]
    outputs={}
    for r in records:
        if not r["id"].startswith("MONEST-AC-"):
            continue
        key=r["id"].removeprefix("MONEST-AC-")
        if key not in targets:continue
        refs=[ref for f in r["fuentes"] if (ref:=reference(f))]
        assert len(refs)>=2,key
        original=Path(refs[0]["path"])
        assert original.name=="nodos.json", key
        old=json.loads(original.read_bytes())
        node=old["AC-"+key]
        assert node["id"]=="AC-"+key and node["nombre"] and node["estado"] and node["obligacion"],key
        paper=Path(refs[1]["path"])
        if "prueba_y_alcance" in node:
            assert paper.name in node["prueba_y_alcance"],(key,paper,node["prueba_y_alcance"])
        ls=paper.read_text(encoding="utf-8-sig").splitlines()
        lo,hi,marker=targets[key]
        hi=hi or len(ls)
        if not (0<lo<=hi<=len(ls)):
            continue
        passage="\n".join(ls[lo-1:hi])
        identifier=re.compile(r"(?<![A-Z0-9-])"+re.escape("AC-"+key)+r"(?![A-Z0-9-])",re.I)
        occurrences=[i for i,l in enumerate(ls,1) if identifier.search(l)]
        if (occurrences and not any(lo<=v<=hi for v in occurrences)) or norm(marker) not in norm(passage):
            if key=="SUFICIENCIA-EN-FRANJA":
                assert node["estado"]=="CONDICIONAL" and "abierta" in node["obligacion"]
                assert "IN08" in passage and "frontera" in norm(passage)
                outputs[r["id"]]=dict(disposition="obligación pendiente en el expediente de origen",
                   primary_document=str(original),primary_sha256=refs[0]["sha256"],original_node=node,
                   mismatched_cited_source=refs[1],historical_statement=r["enunciado"],
                   historical_hypotheses=r["hipotesis"],historical_limitations=r["limitaciones"],
                   location_note="El nodo original mantiene abierta la activación del flujo en la franja. El informe citado desarrolla IN08 en la frontera de independencia; su sección de resultados no demuestra la activación requerida.",new_proof_validation=False)
            continue
        base=dict(primary_document=str(paper),primary_sha256=refs[1]["sha256"],first_line=lo,last_line=hi,
           primary_math_marker=marker,passage_utf8_lf_sha256=sha256(passage.encode()).hexdigest(),
           printed_identifier_lines=[i for i in occurrences if lo<=i<=hi],
           original_node=node, original_node_repository_sha256=refs[0]["sha256"],
           historical_statement=r["enunciado"],historical_hypotheses=r["hipotesis"],
           historical_limitations=r["limitaciones"],historical_dependencies=r["dependencias"],
           source_obligation=node["obligacion"],new_proof_validation=False)
        if key in PUBLIC:
            loc,lean=public_refs(key)
            base.update(disposition="ubicación identificada",article="inertia",anchor_number="§8",
                        primary_bilingual_paragraph=loc,lean_receipts=lean,
                        lean_locator_scope="Módulo del argumento indicado. Sus premisas tipadas se conservan; este localizador no certifica por sí solo todos los estudios históricos relacionados.",
                        lean_evidence=", ".join(t["module"] for t in lean),
                        location_note=r["enunciado"]+" "+r["hipotesis"])
        elif key in UNIVERSAL:
            assert Fraction(49,2000)<UNIVERSAL[key]
            base.update(disposition="consecuencia numérica de la cota universal del artículo",article="main",tex_anchor="t:forest",
                        strict_upper_bound_comparison=["49/2000",str(UNIVERSAL[key])],
                        location_note="El umbral histórico es mayor que 49/2000; se conserva aparte su derivación por reservas.")
        elif key=="SUFICIENCIA-EN-FRANJA":
            assert "abierta" in node["obligacion"]
            base.update(disposition="obligación pendiente en el expediente de origen",
                        location_note=node["nombre"]+". "+node["obligacion"])
        elif key in OPEN_COMPARISON:
            base["location_note"]="Relación con el otro enunciado público aún por cotejar. "+node["obligacion"]
        else:
            base.update(disposition=("control finito de un procedimiento archivado" if key in FINITE else
                                      "resultado del procedimiento de restitución reservado en el archivo"),
                        location_note=r["enunciado"]+" Alcance del procedimiento en su fuente: "+node["obligacion"])
        outputs[r["id"]]=base
    return outputs


if __name__=="__main__":
    data=arc_results()
    print(len(data), "primary section and individual node,", sum("disposition" in d for d in data.values()), "decisions")
    print("unmatched", sorted({s.split("|")[0] for s in SPEC.strip().splitlines()} - {s.removeprefix("MONEST-AC-") for s in data}))
