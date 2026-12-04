"""Identify the private historical classification of supports of optimal occupations.

The underlying object and all guards come from the per-case result table. Every
quoted proof and review is then looked up by its own name, byte count and hash
inside the original frozen inventory. Public small-host and separator statements
apply to the host of the weights; the private cases concern the selected support
of an optimum in that host.
"""
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path, PurePosixPath
from zipfile import ZipFile
from census import OUT

SHELF=OUT.parent/"Checkpoint1"
TABLE=SHELF/"02_RESULTADOS/soportes_seis_regionales.psv"


@lru_cache(maxsize=256)
def archived(lot, member, expected, length):
    p=PurePosixPath(member)
    assert not p.is_absolute() and ".." not in p.parts
    assert all(v.lower()!="nexus_region4" and not v.lower().startswith("round4_") for v in p.parts)
    assert lot==Path(lot).name and lot.startswith("lote-") and lot.endswith(".zip")
    with ZipFile(SHELF/"01_INVENTARIO/copias"/lot) as z:
        data=z.read(member)
    assert len(data)==length and sha256(data).hexdigest()==expected,(lot,member)
    lines=data.decode("utf-8-sig").splitlines()
    return [(i,t) for i,t in enumerate(lines,1) if t.strip()]


def pin_ref(r):
    lines=archived(r["lote"],r["ruta"],r["sha256"],r["bytes"])
    return dict(id=r["id"],archive=r["lote"],member=r["ruta"],sha256=r["sha256"],
                bytes=r["bytes"],first_line=lines[0][0],last_line=lines[-1][0])


def public_host():
    base=OUT/"companions/companion_03_inertia_structure"
    anchors={"es":"hasta once vértices satisface","en":"at most eleven vertices satisfies"}
    pressure={}
    for lang,needle in anchors.items():
        path=base/lang/("inertia_"+lang+".tex")
        hits=[(i,s) for i,s in enumerate(path.read_text(encoding="utf-8").splitlines(),1) if needle in s]
        assert len(hits)==1,(lang,hits)
        index, line=hits[0]
        pressure[lang]=dict(file=path.relative_to(OUT).as_posix(),line=index,
                            paragraph_sha256=sha256(line.encode()).hexdigest())
    return pressure


def selected_support():
    cards=json.loads((OUT/"build/catalogue-claim-cards.json").read_bytes())["cards"]
    statements=TABLE.read_bytes()
    pub=public_host()
    out={}
    cols={"nombre":1,"universo":2,"hipotesis":3,"consecuencia":4,"prueba":5,"estado":8,"limitaciones":10}
    for line_no,line in enumerate(statements.decode("utf-8-sig").splitlines(),1):
        col=line.split("|")
        key=col[0]
        if key not in {f"SS{i:02}" for i in range(13,54)}:
            continue
        assert len(col)==11,(key,len(col))
        card=cards["checkpoint/"+key]
        s=card["statement_fields"]
        assert all(col[i]==s[name] for name,i in cols.items()),key
        assert s["enunciado"]=="Bajo las hipótesis siguientes: "+s["hipotesis"]+" Conclusión: "+s["consecuencia"],key
        src=card["listed_sources"]
        rev=s["auditorias"]
        assert [x["id"] for x in src]==col[6].split(","),key
        assert {x["id"] for x in rev}==set(col[7].split(",")),key
        pins=[pin_ref(r) for r in src]
        receipts=[pin_ref(r) for r in rev]
        primary=pins[0]
        note=("Caso conservado en el suplemento histórico sobre la mitad óptima seleccionada. "
              +s["nombre"]+". El universo de la ficha es «"+s["universo"]+"». "
              +"La sección de modelos pequeños del artículo de inercia controla el número de sitios del grafo soporte de w. "
              +"Se archiva por separado el enunciado sobre la ocupación óptima y sus hipótesis particulares.")
        out[key]=dict(disposition="caso de soporte de la ocupación óptima reservado en el archivo histórico",
                      location_note=note,source_table=TABLE.relative_to(SHELF).as_posix(),
                      source_table_sha256=sha256(statements).hexdigest(),table_line=line_no,
                      table_line_sha256=sha256(line.encode()).hexdigest(),primary_archive=primary["archive"],
                      primary_member=primary["member"],primary_sha256=primary["sha256"],
                      historical_statement=s["enunciado"],historical_hypotheses=s["hipotesis"],
                      historical_proof_locator=s["prueba"],original_recorded_status=s["estado"],
                      historical_limitations=s["limitaciones"],historical_sources=pins,
                      archived_review_objects=receipts,public_comparator=pub,
                      new_proof_validation=False,public_theorem_mapping=False)
    assert len(out)==41
    return out


if __name__=="__main__":
    print(len(selected_support()))
