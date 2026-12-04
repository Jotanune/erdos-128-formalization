"""Labelled four/five-root two-arm functionals on the 410 uncoloured host types."""
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
import itertools,sys,math,gzip,pickle,json,hashlib,time
from pathlib import Path
from fractions import Fraction as F
import numpy as np
D=Path(__file__).resolve().parent
GLOB=D.parent.parent/"c2_global";EXT=D.parent.parent/"sources"/"second"
sys.path.insert(0,str(EXT/"verify"))
from verify_zero_float import gen_tf_graphs_up_to
DEN=40320
HI=F(3197,10000)
def build():
    G=gen_tf_graphs_up_to(8);P=np.array(list(itertools.permutations(range(8))),dtype=np.int16).T
    out={};lookup={}
    for t in (4,5):
        e=list(itertools.combinations(range(t),2));lookup[t]={}
        for h,a in enumerate(G[t][1]):
            masks=[m for m in range(1<<t) if all(not(a[i][j] and m>>i&1 and m>>j&1) for i,j in e)]
            lut=np.zeros(1<<t,dtype=np.int16);lut[masks]=range(len(masks));n=len(masks)
            lookup[t][sum(a[i][j]<<k for k,(i,j) in enumerate(e))]=(h,lut,n)
            out[t,h]=np.zeros((4 if t==4 else 3,410,n,n),dtype=np.int32)
    for col,a in enumerate(G[8][1]):
        A=np.array(a,dtype=np.int16);edge={(i,j):A[P[i],P[j]] for i,j in itertools.combinations(range(8),2)}
        for t in (4,5):
            roots=sum(edge[i,j]<<k for k,(i,j) in enumerate(itertools.combinations(range(t),2)))
            masks=[sum(edge[i,j]<<i for i in range(t)) for j in range(t,8)]
            for cd in np.unique(roots):
                if cd not in lookup[t]:continue
                h,lut,n=lookup[t][cd];ok=np.where(roots==cd)[0];m=[lut[x[ok]] for x in masks]
                ed=edge[t,t+1][ok].astype(bool)
                for k,(j,l) in enumerate([(0,1),(0,1),(0,2)]+([(2,3)] if t==4 else [])):
                    ix=m[j]*n+m[l]
                    out[t,h][k,col]=np.bincount(ix if k==0 else ix[ed],minlength=n*n).reshape(n,n)
    with gzip.open(D/"twoarm_counts.pkl.gz","wb",compresslevel=2) as f:pickle.dump(out,f)
def load():
    with gzip.open(D/"twoarm_counts.pkl.gz","rb") as f:return pickle.load(f)
def coeff(t,b,ell,a,k,cap=HI/2):
    # Return coefficients of [q,P,I,ss,d,sP,sd,ssP]. I=(P+Ess)/2.
    # (P-4b)|s| <= (P-4b)(ell/2+ss/(2ell)). For five roots use an upper density
    # only in the otherwise unavailable ssP, taking the direction according to its sign.
    C=1/(2*ell)-k
    v=[-2*b-2*ell*b,ell/2,1,-2*b-2*b/ell,a,-a,k,C]
    if t==5:v[3]+=(cap if C>=0 else 4*b)*C;v[7]=0
    return list(map(F,v))
def primitives(M,sign):
    v=np.asarray(sign,dtype=int);outer=v[:,None]*v[None,:];K,E,S=M[:3]
    tot=lambda a:a.sum(axis=(-2,-1))
    joint=lambda a,b:np.einsum("...ij,ij->...",a,b)
    P=tot(E)
    # Twice or four times the individual primitive, for a common scaling of 4.
    return np.stack([4*tot(K),2*P,P+joint(E,outer),4*joint(K,outer),
                    2*np.einsum("...ij,i->...",E,v),2*np.einsum("...ij,j->...",S,v),
                    2*joint(S,outer),2*joint(M[3],outer) if len(M)==4 else P*0])
def vector(M,t,b,ell,a,k,sign,cap=HI/2):
    co=coeff(t,b,ell,a,k,cap);d=math.lcm(*(z.denominator for z in co))
    v=np.array([int(z*d) for z in co],dtype=np.int64)@primitives(M,sign)
    return v,4*d*DEN
def spin(M,t,b,ell,a,k,rng):
    co=np.array(coeff(t,b,ell,a,k),dtype=float)
    K,E,S=M[:3];const=co[0]*K.sum()+(co[1]/2+co[2]/4)*E.sum()
    lin=co[4]*E.sum(axis=1)/2+co[5]*S.sum(axis=0)/2
    J=co[2]*E/4+co[3]*K+co[6]*S/2
    if t==4:J+=co[7]*M[3]/2
    J=(J+J.T)/2;const+=np.trace(J);np.fill_diagonal(J,0);n=len(lin)
    if n<=16: # Complete search via the actual branch weights.
        masks=sign_list(n);vals=const+masks@lin+np.sum((masks@J)*masks,axis=1)
        ix=int(np.argmin(vals));return vals[ix],masks[ix]
    signs=rng.choice([-1,1],(96,n));signs[0]=1;signs[1]=-1
    for _ in range(2*n):
        gain=signs*(2*(signs@J)+lin);idx=gain.argmax(axis=1);sel=np.where(gain[np.arange(len(signs)),idx]>1e-14)[0]
        if not len(sel):break
        signs[sel,idx[sel]]*=-1
    vals=const+signs@lin+np.sum((signs@J)*signs,axis=1);j=int(np.argmin(vals));return vals[j],signs[j]
from functools import lru_cache
@lru_cache(None)
def sign_list(n):
    return 2*((np.arange(1<<n)[:,None]>>np.arange(n))&1)-1
VERTS=[(-1,0),(0,1),(1,0),(1,-2),(0,-3),(-1,-2)]
def targets():
    paths=[GLOB/"ratchet"/"global488_primal.npz",GLOB/"fullH_primal.npz"]
    return [(f.stem,np.load(f)["primal"]) for f in paths if f.is_file()]
def scan_one(name,p,M,b):
    # Binary stored floats have an exact rational interpretation as a formal vector.
    w=list(map(F.from_float,map(float,p)));den=math.lcm(*(z.denominator for z in w))
    w=np.array([int(z*den) for z in w],dtype=object);sw=sum(w)
    samples=[];best=[];rng=np.random.default_rng(1284)
    for (t,h),V in M.items():
        obs=np.tensordot(V,p,axes=([1],[0]))/DEN
        if obs[0].sum()<1e-8:continue
        for ell in map(F,("1/24","1/16","1/10","1/6","1/4","1/3","1/2")):
            for a,k in VERTS+[(0,0)]:
                val,sg=spin(obs,t,b,ell,a,k,rng)
                if val< -1e-11:
                    name0=(t,h,str(b),str(ell),int(a),int(k),"".join("+" if x==1 else "-" for x in sg))
                    v,d=vector(V,t,b,ell,a,k,sg);ex=F(int(v.astype(object)@w),d*sw)
                    assert abs(float(ex)-val)<2e-12
                    samples.append((ex,name0))
    samples.sort();data=[dict(margin=str(v),float_display=float(v),rule=list(k)) for v,k in samples]
    file=D/(name+"_"+str(b.numerator)+"_"+str(b.denominator)+"_cuts.json")
    file.write_text(json.dumps(data,indent=1),encoding="utf-8")
    print(name,str(b),len(data),data[0] if data else None,flush=True)
def main():
    if not (D/"twoarm_counts.pkl.gz").exists():build()
    M=load()
    for name,p in targets():
        for b in (F(61,2500),F(243,10000)):scan_one(name,p,M,b)
if __name__=="__main__":main()

