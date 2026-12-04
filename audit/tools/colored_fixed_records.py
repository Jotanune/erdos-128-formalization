"""Identify the active integral local tests and the four anchored interpolants.

The integer tables are reconstructed in colored_base_orbits. The labels here
select the actual nonzero multipliers of the archived two-colour certificates.
"""
from collections import Counter
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
from forest_joint_tables import rat

BASE=Path(__file__).resolve().parents[1]
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()

MOVES={"G_nmove_0":"left","G_nmove_1":"right","G_cut1":"neighbour","G_cut2":"unionPair",
       "G_enmoveA":"oppositeLR","G_enmoveB":"oppositeRL"}
UNIT={key:{key:"1"} for key in (*MOVES,"G_ecut","L_opt","L_deg")}
TERMS={**UNIT,"Half_Y":{"P_j_H4":"1","P_y2_H4":"-489/5000"},
       "Half_prop":{"E_prop":"1","Y_prop":"-489/20000"}}
BASIS=("anc0","anc1","anc2","anc3","anc4","anc5")

def menu(lo,hi):
    return [(0,F(1,2)/(1-hi)),(1,(F(1,2)-lo)/(1-lo)),(0,1),(1,F(1,2))]

def weights(a,b):
    return [1-3*a-3*b+2*a*a+2*b*b+a*b,2*a*a-a-a*b,2*b*b-b-a*b,a*b,4*a-4*a*a,4*b-4*b*b]

def receipt():
    linear=BASE/"build/colored-linear-recipes.json"
    orbit=BASE/"build/colored-base-orbits.json"
    baseline=BASE/"build/colored-scalar-records.json"
    data=json.loads(linear.read_bytes());tables=json.loads(orbit.read_bytes())["tables"]
    scalar=json.loads(baseline.read_bytes())
    passed={row["certificate"]:row for row in scalar["records"]}
    records={};combined=Counter()
    for label,record in sorted(data["proofs"].items()):
        parent=passed[label]
        assert parent["certificate_sha256"]==record["sha256"]
        lo,hi=map(F,parent["box"][0]);expected=menu(lo,hi)
        anchors=[];seen=set();count=Counter()
        for gid,r in record["sides"][0].items():
            key=r["name"]
            if key not in TERMS and key!="anchored":continue
            if key!="anchored":
                assert key not in seen and r["terms"]==TERMS[key]
                seen.add(key)
            else:
                choice=len(anchors);a,b=expected[choice]
                nums=weights(a,b)
                assert {k:str(v) for k,v in zip(BASIS,nums) if v}==r["terms"]
                anchors.append(dict(group=int(gid),choice=choice,prices=list(map(str,nums))))
            flags=[index for index,_ in r["weights"]]
            assert len(set(flags))==len(flags) and all(0<=index<tables[t]["rows"] for index in flags for t in r["terms"])
            assert all(F(wt)>0 for _,wt in r["weights"])
            count[key]+=len(flags)
        assert seen==set(TERMS) and len(anchors)==4
        records[label]=dict(archive=record["sha256"],x=[str(lo),str(hi)],anchors=anchors,counts=dict(sorted(count.items())))
        combined.update(count)
    assert all(combined[k]==data["used_row_names"][k] for k in combined)
    return dict(sources={p.name:sha(p) for p in (linear,orbit,baseline)},moves=MOVES,records=records,
                counts=dict(sorted(combined.items())),fixed=sum(combined.values())-combined["anchored"],
                anchored=combined["anchored"],previous=scalar["active"],total=sum(combined.values())+scalar["active"])

def source(data):
    rows=[]
    for record in data["records"].values():
        lo,hi=map(rat,record["x"])
        for a in record["anchors"]:
            rows.append("  ⟨"+lo+","+hi+","+str(a["choice"])+",!["+",".join(map(rat,a["prices"]))+"]⟩")
    return "\n".join(["import Main_ColoredBooleanAnchors","namespace SparseHalfSuite.ColoredCuts",
        "def storedAnchorPrices : List AnchorPrice:=[",",\n".join(rows)+"]",
        "theorem stored_anchor_prices : storedAnchorPrices.length=68 ∧ storedAnchorPrices.all AnchorPrice.check=true:=by decide +kernel",
        "end SparseHalfSuite.ColoredCuts","#print axioms SparseHalfSuite.ColoredCuts.stored_anchor_prices",""])

if __name__=="__main__":
    d=receipt()
    (BASE/"build/colored-fixed-records.json").write_text(json.dumps(d,indent=2)+"\n",encoding="utf-8")
    (BASE/"lean_suite/Main_ColoredStoredAnchors.lean").write_bytes(source(d).encode())
    print(d["fixed"],d["anchored"],d["total"])
