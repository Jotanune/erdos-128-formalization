"""Exact unoriented-edge energy moments lifted by all root color words, order six."""
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
import itertools, json,pickle,gzip,sys,hashlib
import numpy as np
from fractions import Fraction as F
from pathlib import Path
D=Path(__file__).resolve().parent
S=D.parent/"sources"/"second";sys.path.insert(0,str(S/"verify"))
from verify_zero_float import gen_tf_graphs_up_to
B=F(489,20000)
def table(g,color,p):
    A=np.array(g,dtype=np.int8);a,b,c,d,h,j=p
    matched=A[a,d]*A[b,c]*(1-A[a,b])*(1-A[a,c])*(1-A[d,b])*(1-A[d,c])
    ed=A[h,j]
    residual=lambda v:1-A[a,v]-A[d,v]
    feat=[matched,matched*ed,matched*ed*A[a,h]*A[d,j],matched*ed*residual(h)*A[b,h]*residual(j)*A[c,j]]
    if color is None:return np.array([int(v.sum()) for v in feat])
    pattern=sum((1<<(3-k))*np.array(color)[p[k]] for k in range(4))  # 0=X, 1=Y, most significant bit at root 0
    z=np.zeros((16,4),dtype=np.int32)
    for j,v in enumerate(feat):np.add.at(z[:,j],pattern,v)
    return z
def converted(sumvec,M):
    q,e,c,st=sumvec;s=(F(1,2)-M)/(1-M);K=s*(1-s)/M**2;lim=s*s/(2*K)
    k=min(lim,max(0,st/q)) if q else F(0)
    return dict(kappa=k,K=K,max_kappa=lim,slack=e/2-c-4*B*q-4*K*(2*k*st-k*k*q))
def main():
    dense=D.parent.parent/"agent_489_boxes"
    with gzip.open(dense/"round3_base.pkl.gz","rb") as f:gs=pickle.load(f)["graphs"]
    p=np.array(list(itertools.permutations(range(6)))).T;Z=np.zeros((16,4,len(gs)),dtype=np.int32)
    for k,(rows,cols) in enumerate(gs):
        graph=[[(row>>j)&1 for j in range(6)] for row in rows];Z[:,:,k]=table(graph,cols,p)
    np.save(D/"order6_colored.npy",Z)
    source8=gen_tf_graphs_up_to(8)[8][1];p=np.array(list(itertools.permutations(range(8),6))).T
    H=np.array([table(g,None,p) for g in source8]);assert p.shape[1]==20160
    ws=json.loads((S/"certificates"/"d_star_n8_tight.json").read_bytes(),parse_float=F)["d_star_410"]
    av=[sum(int(h[j])*w for w,h in zip(ws,H))/(sum(ws)*p.shape[1]) for j in range(4)]
    d=converted(av,F(2,5));k=d["kappa"];K=d["K"]
    bvals=[(F(int(e),2)-int(c)-4*B*int(q)-4*K*(2*k*int(st)-k*k*int(q)))/20160 for q,e,c,st in H]
    obj=dict(n8den=20160,n6den=720,order="four root binary colors MSB to LSB, root0,1,2,3 labelled; X=0,Y=1. Edges in roots 03 and 12.",names=["matching","matching_times_2P","matching_times_c03","matching_times_cST"],scaled_P="column 1 is twice energy. For all primitives divide by n6den or n8den first.",n8raw=H.tolist(),n8values=bvals,M="2/5",b=B,threshold=d,
        colored_columns=Z.shape,sha256=hashlib.sha256((D/"order6_colored.npy").read_bytes()).hexdigest())
    (D/"moment6.json").write_text(json.dumps(obj,default=str),encoding="utf-8")
    print("order 6/8 complete; best admissible tangent on archived d*",float(k),float(d["slack"]),obj["sha256"])
if __name__=="__main__":main()

