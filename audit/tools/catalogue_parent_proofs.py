"""Individual concordance of the selected-support, occupancy and cross-family records."""
from functools import lru_cache
from hashlib import sha256
import json,re
from pathlib import Path,PurePosixPath
from zipfile import ZipFile
from census import OUT
from catalogue_primary_index import canonical_hash

# These are explicit dispositions of individual archived cases. The original guards,
# mathematical consequence, proof description and unresolved implications are retained verbatim.
FAMILIES = {
"filtro sobre un soporte seleccionado de tamaño o multiplicidad prescritos":
 "J01 J02 J03 J04 J05 J06 J07 J12 J13 J14 J15 X03 X11 X18 X22 X36",
"ocupaciones, reservas y pagos de una mitad óptima en la cara indicada":
 "J08 J09 J10 J11 J16 J17 J18 J19 J20 O01 O04 O09 O13 O18 O19 O26 O30 O31 O32 O37 O43 O52 O53 O56 O57 O58 O59 O65 O66 X14",
"reducción por máximo, degeneración o paso al límite con las condiciones archivadas":
 "O08 O10 O12 O25 O27 O54 X01 X02 X05 X06 X07 X08 X09 X23 X32 X47 X99 X112 X164",
"cota regional o identidad auxiliar del expediente, con su dominio original":
 "O36 X13 X24 X31 X41 X42 X58 X61 X71 X78 X113 X114 X115 X123 X129",
"testigo finito, separación o barrera del procedimiento indicado":
 "O33 O34 O35 O40 O46 O55 X04 X17 X30 X40 X46 X53 X68 X75 X76 X77 X100 X140 X145",
"cribado parcial con volumen y subconjunto residual explícitos":"X126",
"comparación con enunciado público del compañero de rigidez":"O07 X33",
"extensión histórica cuya cadena numérica debe auditarse para su publicación":"X96 X97 X98",
}
KIND={k:kind for kind,keys in FAMILIES.items() for k in keys.split()}
assert len(KIND)==sum(len(keys.split()) for keys in FAMILIES.values())==105
EXPLICIT={
 "O07":"En el soporte finito positivo los defectos nulos con D=5/16 y c=1/8 dan dieciséis clases de masa 1/16, grado cinco y codegrado dos. La reconstrucción finita formal identifica el cociente de Clebsch y obtiene β=1/64.",
 "X33":"El corolario de rigidez conserva el mismo radio para los grafos finitos ponderados y los grafones del intervalo unidad. La orilla marcada en el aproximante conserva la medida exacta del independiente, incluso en la frontera.",
 "X32":"La transferencia general conserva el valor b en la frontera de independencia h. Su especialización a dos quintos se trata en rigidez.",
 "X31":"La hipótesis invoca densidad media y una supresión de masa antes de aplicar la ventana de grado mínimo. Esta reducción adicional se conserva como deducción privada.",
 "X99":"La estimación es simultánea en la cuota t y el cociente utiliza medias en la diagonal. Admite cocientes con triángulos.",
 "X96":"Para publicar el extremo 1751/10000 se requiere cotejar los seis rectángulos y la mejora 49/100000000 con los perfiles físicos de la deducción.",
 "X97":"La clasificación de igualdad exige comprobar los signos en 87 parejas (k,n) y las 16.546 matrices de orden diez, además de la inducción sobre restos propios de cintura al menos cinco.",
 "X98":"La caída 1/72200 fuera de los dos controles utiliza el conteo uniforme, la clasificación de igualdad anterior y, para el entorno ponderado, la estabilidad de Petersen.",
 "X126":"El volumen 31951/93900 pertenece a un certificado local de nueve tipos. Se mantienen los 6.389 simplex pendientes del registro.",
 "X17":"El salto de la CDF ocurre exactamente en t=x. La desigualdad integrada sobre el intervalo abierto conserva su uso.",
 "O33":"El testigo es físico. Su efecto se limita al levantamiento que fija la energía interna antes de la restauración.",
 "O35":"El control de igualdad Petersen sólo impide exigir el margen estricto de ese criterio de defecto.",
 "X04":"Los dos signos separan las guardas escalares del ensayo a ocho raíces sin certificar la realizabilidad de los parámetros.",
 "X140":"La brecha corresponde a perfiles enteros sobre el control concreto y a los cuatro niveles de energía modificada del cálculo.",
 "X145":"La identificación del grafo tras borrar un vértice describe la incidencia combinatoria del testigo. El grado original se contrasta con la hipótesis del mecanismo estudiado.",
}
PUBLIC={"O07":("r:defects","Rigidity_ClebschDefects","finite_clebsch"),
        "X33":("r:window","Rigidity_GraphonSameWindow","same_independence_window")}
COLUMNS={"nombre":1,"universo":2,"hipotesis":3,"consecuencia":4,"prueba":5,"estado":8,"limitaciones":10}
STORE=OUT.parent/"Checkpoint1"
def sha(blob):return sha256(blob).hexdigest()

@lru_cache(maxsize=256)
def object_record(lot,member,expected,length):
    p=PurePosixPath(member)
    assert not p.is_absolute() and ".." not in p.parts and all(q.lower()!="nexus_region4" and not q.lower().startswith("round4_") for q in p.parts)
    assert re.fullmatch(r"lote-[0-9]+\.zip",lot)
    with ZipFile(STORE/"01_INVENTARIO/copias"/lot) as z:
        info=z.getinfo(member)
        assert info.file_size==length
        with z.open(info) as f:
            h=sha256()
            for chunk in iter(lambda:f.read(1024*1024),b""):h.update(chunk)
    assert h.hexdigest()==expected,(lot,member)
    return dict(archive=lot,member=member,bytes=length,sha256=expected)

def primary_rows(cards,keys=None):
    if keys is None:keys=KIND.keys()
    out={}
    for path in sorted((STORE/"02_RESULTADOS").glob("*.psv")):
        raw=path.read_bytes()
        for i,line in enumerate(raw.decode("utf-8-sig").splitlines(),1):
            k=line.partition("|")[0]
            if k not in keys:continue
            columns=line.split("|")
            s=cards["checkpoint/"+k]["statement_fields"]
            if columns[1]!=s["nombre"]:continue
            assert k not in out and len(columns)==11
            assert all(columns[j]==s[field] for field,j in COLUMNS.items()),(k,columns)
            out[k]=(dict(table=path.name,table_sha256=sha(raw),line=i,record_sha256=sha(line.encode())),columns)
    assert out.keys()==set(keys)
    return out

def parent_proofs():
    cards=json.loads((OUT/"build/catalogue-claim-cards.json").read_bytes())["cards"]
    passages=json.loads((OUT/"build/catalogue-historical-theorem-passages.json").read_bytes())
    original=primary_rows(cards)
    out={}
    for k in sorted(KIND):
        table,col=original[k]
        card=cards["checkpoint/"+k]
        s=card["statement_fields"]
        assert canonical_hash(s)==card["claim_fields_sha256"] and s["prueba"] and s["limitaciones"]
        src=card["listed_sources"];ids=col[6].split(",")
        refs=[dict(id=r["id"],**object_record(r["lote"],r["ruta"],r["sha256"],r["bytes"])) for r in src]
        assert [x["id"] for x in refs]==ids,(k,ids)
        rv=[dict(id=r.get("id"),**object_record(r["lote"],r["ruta"],r["sha256"],r["bytes"])) for r in s["auditorias"] if all(a in r for a in ("lote","ruta","sha256","bytes"))]
        note=EXPLICIT.get(k,s["nombre"]+". "+s["limitaciones"])
        row=dict(disposition=(KIND[k]+" (trazabilidad privada)" if k not in PUBLIC else "ubicación identificada"),
            location_note=note,source_table=table,original_recorded_status=s["estado"],historical_statement=s["enunciado"],
            historical_hypotheses=s["hipotesis"],historical_domain=s["universo"],historical_proof_locator=s["prueba"],
            historical_conclusion=s["consecuencia"],historical_limitations=s["limitaciones"],
            historical_dependencies=s["dependencias"],historical_sources=refs,named_review_objects=rv,
            historical_reviews=s["auditorias"],new_proof_validation=False,public_theorem_mapping=False)
        if k in passages:row["historical_typeset_passages"]=passages[k]["typeset_archive"]
        if k in PUBLIC:
            tag,mod,decl=PUBLIC[k]
            for lang in ("en","es"):
                f=OUT/"companions/companion_02_rigidity"/lang/("rigidity_"+lang+".tex")
                assert f.read_text("utf8").count("\\label{"+tag+"}")==1
            base=OUT/"lean_suite"
            r=json.loads((base/"receipts"/(mod+".json")).read_bytes())
            assert r["source"]==sha((base/(mod+".lean")).read_bytes()) and r["olean"]==sha((base/(mod+".olean")).read_bytes())
            assert "."+decl+"'" in r["output"]
            row.update(public_theorem_mapping=True,article="rigidity",tex_anchor=tag,
                lean_evidence=mod,lean_source_sha256=r["source"],lean_declaration=decl)
            if k=="O07":
                rr=json.loads((base/"receipts/Rigidity_Quotient.json").read_bytes())
                assert "quotient_parameters" in rr["output"] and rr["olean"]==sha((base/"Rigidity_Quotient.olean").read_bytes()) and rr["source"]==sha((base/"Rigidity_Quotient.lean").read_bytes())
                row["lean_quotient_parameters"]=dict(module="Rigidity_Quotient",declaration="quotient_parameters",source_sha256=rr["source"],object_sha256=rr["olean"])
        out[k]=row
    return out
if __name__=="__main__":
    d=parent_proofs()
    (OUT/"build/catalogue-parent-proofs.json").write_bytes((json.dumps(d,ensure_ascii=False,indent=2)+"\n").encode())
    print(len(d),sum(v["public_theorem_mapping"] for v in d.values()))
