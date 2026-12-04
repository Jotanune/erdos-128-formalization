from pathlib import Path
import os,json,shutil,hashlib,math,sys
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[k]="3"
from fractions import Fraction as F
HERE=Path(__file__).resolve().parent;H=HERE.parent
def read(p):return json.loads(p.read_bytes())
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main(b):
    b=F(b);key=str(b).replace("/","d");branch=H/"c2_marked";rec=read(branch/("partition_"+key+".json"))
    assert not rec["remaining"] and not rec["unprocessed"]
    dest=HERE/("global_"+key);dest.mkdir(exist_ok=True)
    lo=F(1243,5000);hi=F(3197,10000);steps=[];hashes={};blocks=[];mod="G"+key.replace("d","D")
    for idx,(name,l,h,m) in enumerate(sorted(rec["accepted"],key=lambda z:F(z[1]))):
        assert F(l)==lo and F(h)>lo;lo=F(h)
        p=branch/(name+".json");v=read(p);check=branch/("external_counter_slabcheck_"+name[5:]+".json");w=read(check)
        assert w["dual_sha"]==sha(p) and len(v["columns"])==410 and w["columns"]==v["columns"] and w["differences"]==0
        values=list(map(F,v["columns"]));assert max(values)==F(w["certified_max"])==F(m)<0
        for f in (p,check):
            q=dest/f.name
            if q.exists():assert q.read_bytes()==f.read_bytes()
            else:shutil.copyfile(f,q)
            hashes[q.name]=sha(q)
        steps.append(dict(l=l,h=h,terms=len(v["active_rows"]),maximum=m,proof=p.name,independent=check.name))
        den=math.lcm(*(z.denominator for z in values));ints=[int(z*den) for z in values]
        ns=mod+"B"+str(idx);source=(HERE/"Columns489.lean").read_text("utf8").replace("HybridBand489",ns)
        modtext=source[:source.index("def columns")]+"def columns : List Int := ["+",\n".join(map(str,ints))+"]\ndef denominator : Nat := "+str(den)+"\ndef worst : Int := "+str(max(ints))+"\n"+source[source.index("theorem number_of_types"):]
        path=HERE/(ns+".lean");path.write_text(modtext,"utf8");hashes["../"+path.name]=sha(path);blocks.append(ns)
    assert lo==hi
    bridge=H/"margin"/"closure489"/"GlobalDensityBridge.lean";assert bridge.is_file()
    out=dict(target=str(b),conclusion="strict" if b>F(3,125) else "non-strict",domain=rec["band"],assumptions="Finite normalized weighted triangle-free graph; cheap-cut theorem and two published BCL density tails. Only a contradicting graph needs all cut prices at least 1/25.",bins=steps,proofs=len(steps)*410,lean_table_modules=blocks,
        full_lean_graph_to_table="open",bridge_sha256=sha(bridge),files=hashes)
    p=dest/"FREEZE.json"
    if p.exists():assert read(p)==out
    else:p.write_text(json.dumps(out,indent=2),"utf8")
    print(p,sha(p),len(steps))
if __name__=="__main__":main(sys.argv[1])

