"""Individually located primary witnesses for historically discarded procedures.

Line intervals are one-based and inclusive. Each mathematical scope is read together
with the catalogue's original full statement, assumptions and limitations.
"""
from hashlib import sha256
import json
from pathlib import Path
from catalogue_review_records import INDEX, reference

# The witness passages and numbers distinguish two different statements even
# when the source document is the same. No record here asserts a universal bound.
WITNESSES = {
    "CP3-C": ([(3,6),(26,36),(60,84)], ["39/100","proporcional"],
        "Presión de empaquetamiento y restitución por una contracción proporcional en la familia de control."),
    "MONCOT-BALANCED-G340": ([(53,59)],["1297","1603","4641","1296","1600","4624"],
        "Coste total de una bisección en los tres grafos indicados."),
    "MONCOT-BORELL-SDP": ([(103,133)],["coordenada a coordenada","Borell","por orilla"],
        "Redondeo gaussiano por coordenadas de la solución invariante con signos equilibrados en esperanza."),
    "MONCOT-ASYM-LOCAL": ([(72,103)],["Teorema 3","n/16","Clebsch"],
        "Bisecciones localmente óptimas bajo intercambios equilibrados del tamaño especificado."),
    "MONCOT-PSD-FIXED-Q": ([(26,54),(62,73)],["1/2000000","5651","U(q)"],
        "Separación por precio sobre los dos soportes fijados de la relajación."),
    "MONEST-F-OPT-RESIDUAL": ([(13,25)],["K_{4,2}","12)","copia"],
        "Extender un óptimo residual para la copia designada en el grafo de doce sitios."),
    "MONEST-F-LEY-C5": ([(58,64)],["45s","18s","coordinada"],
        "Ley de selección por bloques para el empaquetamiento dado del pentágono equilibrado."),
    "MONEST-AGF-H14": ([(5,14),(40,62)],["48","98","4s"],
        "Cuota prefijada en el independiente y cuotas variables en empaquetamientos máximos de la familia de catorce sitios."),
    "MONEST-IP14-ESTRELLA": ([(6,11),(24,30)],["9/400","1/50","estrella"],
        "Política de una sola estrella correlacionada en el Petersen uniforme."),
    "MONEST-IP62-BARRERA": ([(10,23)],["131","6400","pieza"],
        "Cuota media en cada uno de los tres pentágonos y baricentro simultáneo en cada sitio."),
    "MONEST-SIGNLESS-GRAM": ([(44,53),(74,102)],["tres valores","Gram"],
        "Realización escalar simultánea de la Gram de la perturbación del modo inferior."),
    "MONEST-ESPECTRO-CAJA": ([(44,62),(96,102)],["1/48","Petersen","Wagner","C5"],
        "Mitades de la familia espectral centrada en caja sobre tres controles uniformes."),
    "MONEST-ESPECTRO-MEDIANA": ([(78,87)],["150 > 141","simple"],
        "Umbral de mediana del autovector mínimo en el Clebsch perturbado de orden 84."),
    "MONEST-ESPECTRO-PUNTUACION": ([(96,110)],["10377/500000","2151/250000"],
        "Perfiles que dependen solo de la autofunción mínima en el control conexo."),
    "MONCOT-LOG-W240-ANILLOS": ([(77,87)],["60829/2592000","137186269/5880000000","23/1000"],
        "Miembros derechos de la compra especificada para particiones equilibradas de seis y siete clases."),
    "MONCOT-LOG-SECCIONES-ACOPLAMIENTO": ([(19,30),(54,77)],["16809","722000","s^2/81"],
        "Representantes por clase y leyes conjuntas con presupuesto medio en dos controles distintos."),
}


def method_witnesses():
    records = json.loads(INDEX.read_text(encoding="utf-8-sig"))["records"]
    outputs = {}
    for card in records:
        if card["id"] not in WITNESSES:
            continue
        key = card["id"]
        assert card["estado"] == "NO_GO_METHOD"
        ranges, needles, scope = WITNESSES[key]
        ref = reference(card["fuentes"][0])
        assert ref, key
        path = Path(ref["path"])
        lines = path.read_text(encoding="utf-8-sig").splitlines()
        pieces = []
        passages = []
        for lo,hi in ranges:
            assert 0<lo<=hi<=len(lines), (key,lo,hi,len(lines))
            passage = "\n".join(lines[lo-1:hi])
            pieces.append(passage)
            passages.append({"first_line":lo,"last_line":hi,
                             "utf8_lf_sha256":sha256(passage.encode()).hexdigest()})
        text = "\n".join(pieces).lower()
        assert all(w.lower() in text for w in needles), (key,[w for w in needles if w.lower() not in text])
        outputs[key] = dict(disposition="barrera de método cotejada en el texto primario",
            primary_document=str(path),primary_sha256=ref["sha256"],primary_passages=passages,
            location_note=scope,historical_statement=card["enunciado"],historical_hypotheses=card["hipotesis"],
            historical_dependencies=card["dependencias"],historical_limits=card["limitaciones"])
    assert outputs.keys()==WITNESSES.keys()
    return outputs


if __name__=="__main__":
    print(len(method_witnesses()))
