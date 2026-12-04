"""Independently count disjoint four-vertex patterns and verify imported scalar-bound premises."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from pathlib import Path
from fractions import Fraction as F
from functools import lru_cache
import itertools,json,hashlib,math
import numpy as np
from verify_c4_slab import names,P,C,H
def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def get(path):return json.loads(path.read_bytes())
def code(G,order):return sum(1<<k for k,(i,j) in enumerate(itertools.combinations(order,2)) if G[i][j])
@lru_cache(None)
def tables():
    gs=names.gen_tf_graphs_up_to(8);lu={}
    for i,g in enumerate(gs[4][1]):
        for a in itertools.permutations(range(4)):lu[code(g,a)]=i
    out=np.zeros((410,7,7),dtype=int)
    for k,g in enumerate(gs[8][1]):
        for subset in itertools.combinations(range(1,8),3):
            s=(0,)+subset;t=tuple(j for j in range(8) if j not in s)
            i,j=lu[code(g,s)],lu[code(g,t)]
            out[k,i,j]+=1;out[k,j,i]+=1
    assert np.all(out.sum(axis=(1,2))==70)
    return out

def obj(key):
    _,sg,vec,cap=key.split("_");sg=int(sg);v=np.array([int(a) for a in vec.split(".")],dtype=object)
    assert sg in (1,-1) and len(v)==7
    return (tables().sum(axis=2)@v)*F(sg,70)-F(cap)

@lru_cache(None)
def lifted(key,b,l,h,I):
    _,seal=key.split("_");assert len(seal)==64 and all(t in "0123456789abcdef" for t in seal)
    p=C/"anchors"/(seal+".json");assert digest(p)==seal
    a=get(p);assert F(a["b"])<=b and F(a["lo"])<=l<h<=F(a["hi"]) and F(a["I"])<=I
    lo,hi=map(F,a["bounds"]);assert lo<hi
    v=tuple(map(int,a["contrast"]));vec=".".join(map(str,v))
    for sign,cap,z in ((-1,-lo,a["negative"]),(1,hi,a["positive"])):
        source=C/"anchors"/z["source"];counter=P/z["counter"]
        assert source.parent==(C/"anchors") and counter.parent==P
        src,ctr=get(source),get(counter)
        assert digest(source)==ctr["dual_sha"]==z["sha"] and digest(counter)==z["replay_sha"]
        assert ctr["columns"]==src["columns"] and len(ctr["columns"])==410 and F(ctr["certified_max"])<0 and ctr["differences"]==0
        assert [F(src[x]) for x in ("b","lo","hi","minimum_cut_cost")]==[F(a[x]) for x in ("b","lo","hi","I")]
        condition=[(lab,F(w)) for lab,w in src["active_rows"] if lab[0].startswith(("OB4_","LIFT4_"))]
        assert condition==[(["OB4_"+str(sign)+"_"+vec+"_"+str(cap)],F(1))]
    joint=tables();q=np.asarray(v,dtype=object);z=joint.sum(axis=2)@q;z2=joint.reshape(410,-1)@np.outer(q,q).ravel()
    return (z*(lo+hi)-z2)*F(1,70)-lo*hi

def anchor(srcname):
    import floor_union as fu
    a=get(C/srcname);root=C/"anchors";root.mkdir(exist_ok=True)
    b,l,h,i=map(F,(a["target"],a["l"],a["h"],a["I"]));vec=a["contrast"]
    pkg=dict(b=str(b),lo=str(l),hi=str(h),I=str(i),contrast=vec)
    rb=[]
    for proof in a["proofs"]:
        sg=proof["sign"];max0=F(proof["maximum"]);cap=F(math.floor(10000*max0)+1,10000)
        vals=[F(z)-cap for z in proof["all_host_prices"]];assert max(vals)<0
        k="OB4_"+str(sg)+"_"+".".join(map(str,vec))+"_"+str(cap)
        label="anchor_"+hashlib.sha256((srcname+k).encode()).hexdigest()[:20]
        name=label+".json";p=root/name
        d=dict(b=str(b),lo=str(l),hi=str(h),minimum_cut_cost=str(i),active_rows=proof["weights"]+[[[k],"1"]],exact=str(max(vals)),columns=list(map(str,vals)),role="conditional contradiction under "+k)
        blob=json.dumps(d,indent=1).encode()
        if p.exists():assert p.read_bytes()==blob
        else:p.write_bytes(blob)
        counter=P/("external_counter_audit_"+name)
        if not counter.exists() or get(counter)["dual_sha"]!=digest(p):fu.enhanced(p,i)
        pkg["positive" if sg==1 else "negative"]=dict(source=name,counter=counter.name,sha=digest(p),replay_sha=digest(counter))
        rb.append(cap if sg==1 else -cap)
    pkg["bounds"]=list(map(str,rb));blob=json.dumps(pkg,indent=2).encode();seal=hashlib.sha256(blob).hexdigest();(root/(seal+".json")).write_bytes(blob)
    raw=lifted("LIFT4_"+seal,b,l,h,i)
    witness=srcname.split("_range_")[0];v=get(C/(witness+"_disjoint_four.json"));pw=np.array(v["primal_mass"],dtype=object)
    value=sum(pw*raw)/v["total"];print("certified scalar bounds",list(map(str,rb)),seal,str(value),flush=True)
    (root/(seal+"_diagnosis.json")).write_text(json.dumps(dict(bounds=pkg["bounds"],value=str(value),key="LIFT4_"+seal,scope=srcname),indent=2),"utf8")
if __name__=="__main__":
    import sys
    for f in sys.argv[1:]:anchor(f)
