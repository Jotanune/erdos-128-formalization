import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
from pathlib import Path
import pickle,gzip,sys,itertools,json,hashlib,time
import numpy as np
from fractions import Fraction as F
HERE=Path(__file__).resolve().parent
SP=HERE.parent/"sources"/"second";sys.path.insert(0,str(SP/"verify"))
from verify_zero_float import gen_tf_graphs_up_to
def cells(g,cols=None):
    n=len(g);out=[[0]*4 for _ in range(16 if cols is not None else 1)]
    for seeds in itertools.combinations(range(n),4):
        ee=[uv for uv in itertools.combinations(seeds,2) if g[uv[0]][uv[1]]]
        if len(ee)!=2 or set(ee[0])&set(ee[1]):continue
        remainder=[v for v in range(n) if v not in seeds]
        for edge1,edge2 in itertools.permutations(ee):
            for a,d in itertools.permutations(edge1):
                for b,c in itertools.permutations(edge2):
                    code=(8*cols[a]+4*cols[b]+2*cols[c]+cols[d]) if cols is not None else 0
                    row=out[code]
                    for h,i in itertools.permutations(remainder,2):
                        row[0]+=1
                        if not g[h][i]:continue
                        row[1]+=1;row[2]+=g[a][h]*g[d][i]
                        isS=g[b][h] and not(g[a][h] or g[d][h]);isT=g[c][i] and not(g[a][i] or g[d][i])
                        row[3]+=int(isS and isT)
    return out
def run():
    start=time.monotonic();rec=json.loads((HERE/"moment6.json").read_bytes());M=F(rec["M"]);B=F(rec["b"])
    with gzip.open(HERE.parent.parent/"agent_489_boxes"/"round3_base.pkl.gz","rb") as f:graphs=pickle.load(f)["graphs"]
    z=np.load(HERE/"order6_colored.npy");assert z.shape==(16,4,1031)
    for i,(adj,col) in enumerate(graphs):
        g=[[(v>>j)&1 for j in range(6)] for v in adj]
        assert cells(g,col)==z[:,:,i].tolist()
    k=F(rec["threshold"]["kappa"]);s=(F(1,2)-M)/(1-M);K=s*(1-s)/(M*M)
    assert 0<=2*K*k<=s*s
    for i,g in enumerate(gen_tf_graphs_up_to(8)[8][1]):
        (v,)=cells(g);assert v==rec["n8raw"][i]
        q,e,c,st=v;assert (F(e,2)-c-4*B*q-4*K*(2*k*st-k*k*q))/20160==F(rec["n8values"][i])
    d=dict(colored_columns=1031,color_cases=16,uncolored_columns=410,checks=1031*16*4+410*4,integer_error=0,seconds=time.monotonic()-start,
        sha256=hashlib.sha256((HERE/"order6_colored.npy").read_bytes()).hexdigest())
    (HERE/"six_receipt.json").write_text(json.dumps(d,indent=2),encoding="utf-8");print(d)
if __name__=="__main__":run()

