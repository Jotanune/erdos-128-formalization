"""Identify the single-column archived rows with the two simultaneous price lemmas."""
from collections import Counter
import json
from pathlib import Path
import re
from fractions import Fraction as F
from colored_fixed_records import BASE,sha

def constructor(name,branch):
    v=re.fullmatch(r"(floor|cross|swap|window)([01])([01])([01])",name)
    if v:
        a,b,c=v.group(2,3,4)
        return ("plain",["crossing" if v[1]=="cross" else v[1],a=="0",b=="0",c=="1"])
    if name=="parity":return ("plain",["parity"])
    if name in ("C26X","C26Y"):return ("plain",["cubic",name.endswith("Y")])
    v=re.fullmatch(r"(root|alt)([xyXY])([12])_([01])",name)
    if v:
        return ("plain",["reference",v[3]=="2",v[4]=="1",v[1]=="alt",v[2].lower()=="y"])
    v=re.fullmatch(r"threshold([UR])([xy])([01])",name)
    if v:return ("marked",["threshold",v[1]=="U",v[2]=="x",v[3]=="1"])
    v=re.fullmatch(r"([UR])([XY])(0|0\.5|1)",name)
    if v:
        assert v[1]=="R" or branch=="large"
        return ("marked",["buy",v[1]=="U",v[2]=="Y",int(F(v[3])*2)])
    if name in ("satX","satY"):
        assert branch=="small"
        return ("marked",["saturated",name=="satY"])
    if name=="regime":
        assert branch in ("small","large")
        return ("marked",["regime",branch=="large"])

def receipt():
    linear=BASE/"build/colored-linear-recipes.json";orb=BASE/"build/colored-feature-orbits.json"
    orbit=json.loads(orb.read_bytes());rows=json.loads(linear.read_bytes())
    totals=Counter();entries={}
    for label,record in sorted(rows["proofs"].items()):
        defs=[]
        for side,groups in enumerate(record["sides"]):
            for gid,r in groups.items():
                k=constructor(r["name"],record["regime"])
                if k is None:continue
                kind,f=k;name=r["name"];prefix="main" if side==0 else "aux"
                assert kind==("plain" if side==0 else "marked")
                assert name in orbit[["unmarked_features","marked_features"][side]]
                sign=-1 if name=="regime" and record["regime"]=="small" else 1
                assert r["terms"]=={prefix+name:str(sign)}
                assert len(r["weights"])==1 and r["weights"][0][0]==0 and F(r["weights"][0][1])>0
                defs.append({"id":gid,"side":side,"name":name,"constructor":f,"sign":sign})
                totals[name]+=1
        entries[label]=dict(archive=record["sha256"],regime=record["regime"],rows=defs)
    assert all(totals[k]==rows["used_row_names"][k] for k in totals)
    return dict(sources={p.name:sha(p) for p in (linear,orb)},totals=dict(sorted(totals.items())),active=sum(totals.values()),records=entries)

if __name__=="__main__":
    d=receipt()
    (BASE/"build/colored-feature-records.json").write_text(json.dumps(d,indent=2)+"\n",encoding="utf-8")
    print(len(d["totals"]),d["active"])
