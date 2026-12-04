from pathlib import Path
import os
for t in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[t]="3"
import json,shutil,hashlib,math,sys
from fractions import Fraction as F
here=Path(__file__).resolve().parent;H=here.parent
r=lambda p:json.loads(p.read_bytes())
def main():
    source=H/"c2_global";d=r(source/"fullH_receipt.json");re=r(H/"c2_marked"/"external_counter_fullH.json")
    assert re["columns"]==d["ceilings"] and re["dual_sha"]==d["dual_sha256"]
    v=list(map(F,re["columns"]));assert len(v)==410 and max(v)==F(d["maximum"])<0
    j=r(H/"c2_physical"/"HC_columns_receipt.json"); assert len(j)>0
    frozen={}
    for path in [source/"fullH_dual.json",source/"fullH_receipt.json",source/"independent_tables.json",H/"c2_physical"/"HC_columns_receipt.json",H/"c2_marked"/"external_counter_fullH.json",H/"sources"/"second"/"LICENSE"]:
        name=path.name if path.name!="LICENSE" else "ERIKSSON_MIT_LICENSE"
        dest=here/name
        if dest.exists():assert dest.read_bytes()==path.read_bytes()
        else:shutil.copyfile(path,dest)
        frozen[name]=hashlib.sha256(dest.read_bytes()).hexdigest()
    d0=math.lcm(*(z.denominator for z in v));worst=max(int(z*d0) for z in v)
    src=(H/"global"/"GlobalN8.lean").read_text("utf8");start=src.index("def columns");end=src.index("theorem number_of_types")
    lean=(src[:start]+"def columns : List Int := ["+",\n".join(str(int(x*d0)) for x in v)+"]\ndef denominator : Nat := "+str(d0)+"\ndef worst : Int := "+str(worst)+"\n"+src[end:]).replace("GlobalN8","HybridBand489")
    (here/"Columns489.lean").write_text(lean,"utf8")
    frozen["Columns489.lean"]=hashlib.sha256((here/"Columns489.lean").read_bytes()).hexdigest()
    p=here/"BAND_FREEZE.json"
    rec=dict(target="489/20000",scope="regional dual functional at beta >= T; physical hypotheses and universal reduction must be verified separately",domain=d["domain"],terms=len(r(source/"fullH_dual.json")),num_types=410,max=str(max(v)),files=frozen)
    if p.exists():assert r(p)==rec
    else:p.write_text(json.dumps(rec,indent=2),"utf8")
    print(rec)
if __name__=="__main__":main()

