"""Pin the exact coefficients, two ceilings and endpoint convention of each joint leaf."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json
from zipfile import ZipFile

SUITE = Path(__file__).resolve().parents[1]
PACKAGE = SUITE/"main_paper/en/anc/forest.zip"

def audit():
    with ZipFile(PACKAGE) as archive:
        raw = archive.read("forest.json")
        source_hashes = {name: sha256(archive.read(name)).hexdigest() for name in
                         ("duales_polinomicos.py","intervalos_centrados.py","verificar_momentos_conjuntos.py","momentos_conjuntos.py")}
    forest = json.loads(raw)
    assert not forest["pending"] and forest["open"] is None and forest["umbral"]=="49/2000"
    modes = Counter()
    assignments = sha256()
    for event_no,event in enumerate(forest["events"],1):
        if event.get("why")!="momentos_conjuntos":
            continue
        coefficients = [[Fraction(x) for x in row] for row in event["coefficients"]]
        ceilings = list(map(Fraction,event["ceilings"]))
        assert len(ceilings)==len(coefficients)==2 and all(len(row)==5 for row in coefficients)
        assert all(row[k]>=0 for row in coefficients for k in (0,1,4))
        assert ceilings[0]>=0 and 0<=ceilings[1]<=1
        endpoint,centered,fast=(event.get(key,False) for key in ("upper_price","centered","fast"))
        assert all(type(v) is bool for v in (endpoint,centered,fast))
        assert (not fast or centered) and (not centered or endpoint)
        mode="centered-fast" if fast else "centered" if centered else "upper-cut" if endpoint else "varying-cut"
        modes[mode]+=1
        numbers=[str(x) for row in coefficients for x in row]+list(map(str,ceilings))
        assignments.update(("|".join([str(event_no),mode,*numbers])+"\n").encode("ascii"))
    count=sum(modes.values())
    assert count==forest["moments"]==20433
    return dict(joint_leaves=count,dual_rows=2*count,coefficient_entries=10*count,ceilings=2*count,
                price_modes=dict(sorted(modes.items())),assignment_sha256=assignments.hexdigest(),
                forest_sha256=sha256(raw).hexdigest(),verifier_source_sha256=source_hashes,
                scope="Coefficient decoding, signs, ceilings and recorded endpoint flags. These checks do not replay the degree-polynomial inequalities.")

if __name__=="__main__":
    data=audit()
    (SUITE/"build/forest-archived-duals.json").write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")
    print(data["joint_leaves"],data["price_modes"],data["assignment_sha256"])
