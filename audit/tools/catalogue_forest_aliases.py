"""Link monograph variants against their original numbered JSONL records."""
from pathlib import Path
import json
from census import OUT, MON, sha

def forest_aliases():
    primary = OUT.parent/"Checkpoint2_20261119/RESULTADOS_Y_OBLIGACIONES.jsonl"
    digest = sha(primary)
    assert digest=="a6573d6c3e58b036dd20fba1c5c90d9cea512f1051c1bb62f409edce0e014e02"
    records = {r["id"]:r for r in json.loads((MON/"01_INDICE_MAESTRO/TODOS_LOS_RESULTADOS.json").read_text(encoding="utf-8-sig"))["records"]}
    pairs = {}
    for number,line in enumerate(primary.read_text(encoding="utf-8-sig").splitlines(),1):
        p=json.loads(line)
        if p["id"] not in {f"L{j:02}" for j in range(1,27)}|{"EXT_BCL"}:
            continue
        hist=records["HIST-"+p["id"]]
        canonical=records["MONCOT-"+p["id"].replace("_","-")]
        assert p["enunciado"]==hist["enunciado"] and p["conclusion"]==hist["consecuencia"]
        assert canonical["enunciado"]==p["enunciado"]+" "+p["conclusion"]
        assert hist["hipotesis"]==p["hipotesis"]==canonical["hipotesis"]
        assert hist["universo"]==p["objeto_y_representante"]==canonical["universo"]
        assert hist["estado"]==p["validez"]==canonical["estado"]
        assert any(v["registro"]==number and v["sha256"]==digest for v in hist["versiones"])
        assert any(v["sha256"]==digest for v in canonical["fuentes"])
        pairs[hist["id"]]=dict(equivalent_public_record=canonical["id"],primary_document="Checkpoint2_20261119/"+primary.name,primary_sha256=digest,primary_line=number)
    assert len(pairs)==27
    return pairs
