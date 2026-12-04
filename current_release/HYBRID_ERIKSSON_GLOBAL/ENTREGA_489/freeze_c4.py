"""Freeze a partition only after a second, independent arithmetic evaluation has reproduced all prices."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from pathlib import Path
from fractions import Fraction as F
import math,json,hashlib,sys,shutil
D=Path(__file__).resolve().parent
H=D.parent
def read(p):return json.loads(p.read_bytes())
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save(p,content):
    if p.exists():assert p.read_bytes()==content,p
    else:p.write_bytes(content)
def freeze(tag):
    part=read(H/"c4_master"/(tag+"_partition.json"));assert not part["left"] and not part["open"]
    b=F(part["b"]);assert b>=F(3,125)
    dest=D/("global_"+str(b).replace("/","d"));dest.mkdir(exist_ok=True)
    lo=F(1243,5000);hi=F(3197,10000);bins=[];files={};modules=[]
    for ix,(name,l,h,m) in enumerate(sorted(part["accepted"],key=lambda z:F(z[1]))):
        assert lo==F(l)<F(h)<=hi;lo=F(h)
        p=H/"c4_master"/(name+".json");check=H/"c2_marked"/("external_counter_audit_"+name+".json")
        v=read(p);w=read(check);values=[F(z) for z in v["columns"]]
        assert list(map(F,(v["b"],v["lo"],v["hi"])))==[b,F(l),F(h)]
        assert w["dual_sha"]==sha(p) and len(values)==410 and w["columns"]==v["columns"] and w["differences"]==0
        assert max(values)==F(w["certified_max"])==F(m)<0
        for f in (p,check):
            destp=dest/f.name;save(destp,f.read_bytes());files[f.name]=sha(destp)
        bins.append(dict(l=l,h=h,terms=len(v["active_rows"]),maximum=m,proof=p.name,independent=check.name))
        den=math.lcm(*(z.denominator for z in values));ints=[int(z*den) for z in values]
        mod="H"+str(b).replace("/","D")+"B"+str(ix)
        template=(D/"Columns489.lean").read_text("utf8").replace("HybridBand489",mod)
        modtext=template[:template.index("def columns")]+"def columns : List Int := ["+",\n".join(map(str,ints))+"]\ndef denominator : Nat := "+str(den)+"\ndef worst : Int := "+str(max(ints))+"\n"+template[template.index("theorem number_of_types"):]
        path=D/(mod+".lean");save(path,modtext.encode());files["../"+path.name]=sha(path);modules.append(mod)
    assert lo==hi
    deps=["margin/closure489/PrintedBCL.lean","c2_marked/local_gram_independent.json","c2_marked/verify_c4_slab.py","c2_marked/DensityLocalizer.lean","c2_physical/next/fractional/verified_columns.py"]
    if b==F(3,125):deps.append("margin/closure489/cheap_freeze.json")
    record=dict(target=str(b),conclusion="strict",hypotheses="Finite simple triangle-free graph with a real normalized nonnegative weight. Published BCL cut/density tails and completion results.",density=[str(F(1243,5000)),str(hi)],bins=bins,types_per_bin=410,independently_compared=410*len(bins),lean_modules=modules,full_graph_to_table_lean="open",dependencies={x:sha(H/x) for x in deps},files=files)
    p=dest/"FREEZE.json";save(p,json.dumps(record,indent=2).encode());print(str(b),sha(p),*modules)
if __name__=="__main__":freeze(sys.argv[1])
