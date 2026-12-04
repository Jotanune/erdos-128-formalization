import os
for name in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","NUMEXPR_NUM_THREADS"): os.environ[name]="1"
from pathlib import Path
import math,sys,itertools,json,time,pickle,gzip
from fractions import Fraction as F
import numpy as np
from scipy import sparse
from functools import lru_cache
D=Path(__file__).resolve().parent
EXT=D.parent/"sources"/"second"
sys.path.insert(0,str(EXT/"verify"))
import verify_zero_float as erik
P8=np.array(list(itertools.permutations(range(8))),dtype=np.int16).T
T=F(489,20000)
C=F(163,500)
def write(name,obj):
    (D/name).write_text(json.dumps(obj,indent=1,default=str),encoding="utf-8")
def rd(name):return json.loads((D/name).read_bytes())
def loadp(name):
    with gzip.open(D/name,"rb") as f:return pickle.load(f)
def savep(name,obj):
    with gzip.open(D/name,"wb",compresslevel=2) as f:pickle.dump(obj,f)
@lru_cache(None)
def graphs():return erik.gen_tf_graphs_up_to(8)
def types():
    g=graphs()
    return [(t,i,gr) for t in (1,2,3,4) for i,gr in enumerate(g[t][1])]
def masks(ta):
    return [i for i in range(1<<len(ta)) if all(not(ta[a][b] and i>>a&1 and i>>b&1) for a,b in itertools.combinations(range(len(ta)),2))]
def weights():
    w=json.loads((EXT/"certificates"/"d_star_n8_tight.json").read_text(),parse_float=F)["d_star_410"]
    return list(map(F,w))
def kkey(t,i):return str(t)+"_"+str(i)
def build():
    typ=types();tables={}
    for t,i,ta in typ:
        pats=masks(ta);n=len(pats);lut=np.full(1<<t,-1,dtype=np.int16);lut[pats]=np.arange(n)
        tables[(t,i)]=(pats,lut,[],[],[])
    for hid,adj in enumerate(graphs()[8][1]):
        A=np.array(adj,dtype=np.int16);ed={(u,v):A[P8[u],P8[v]] for u,v in itertools.combinations(range(8),2)}
        for t in (1,2,3,4):
            pats0=sum((ed[j,k]<<bit for bit,(j,k) in enumerate(itertools.combinations(range(t),2))),np.zeros(P8.shape[1],dtype=np.int16))
            attachments=[sum((ed[j,k]<<j for j in range(t))) for k in range(t,t+4)]
            for ti,ta in enumerate(graphs()[t][1]):
                pats,lut,cs,ns,rs=tables[t,ti];n=len(pats)
                wanted=sum(ta[u][v]<<j for j,(u,v) in enumerate(itertools.combinations(range(t),2)))
                ind=np.flatnonzero(pats0==wanted)
                if not len(ind):rs.append(0);continue
                idx=ed[t,t+1][ind].astype(np.int32)
                for at in attachments:idx=idx*n+lut[at[ind]]
                codes,counts=np.unique(idx,return_counts=True);cs.append(codes);ns.append(counts.astype(np.int32));rs.append(len(codes))
        if hid%100==0:print("hist",hid,flush=True)
    for (t,i),(pats,lut,cs,ns,rs) in tables.items():
        ind=np.r_[0,np.cumsum(rs)];h=sparse.csr_matrix((np.concatenate(ns),np.concatenate(cs),ind),shape=(410,2*len(pats)**4))
        sparse.save_npz(D/("hist_"+kkey(t,i)+".npz"),h)
    print("done")
if __name__=="__main__":build()

