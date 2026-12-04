import os
for var in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[var]="3"
from pathlib import Path
from fractions import Fraction as F
from functools import lru_cache
import sys,json,math,hashlib
import numpy as np
from spectral import arrays,energy,tangent,clip_path,TOL
from scipy import sparse
P=Path(__file__).parent
KEYS=("Gstar","MP","Mmin","H1star","H1G1")
def read(name):return json.loads((P/name).read_text(encoding="utf-8-sig"))
def append(name,obj):
    with (P/name).open("a",encoding="utf-8") as f:print(json.dumps(obj,separators=(",",":")),file=f)
def oldrows():
    rows=read("bank.json")
    rows += [dict(name="C5plusK2",units=[8]*5+[5,5],edges=[[0,1],[1,2],[2,3],[3,4],[0,4],[5,6]]),
             dict(read("search.json")["winners"]["clip"]["row"],name="star10_winner")]
    return rows
def admissible(row):
    e=[set() for _ in row["units"]];assert min(row["units"])>0
    for i,j in row["edges"]:
        assert i<j and j not in e[i];e[i].add(j);e[j].add(i)
    assert all(not e[i].intersection(e[j]) for i,j in row["edges"])
class Model:
    def __init__(self,row):
        admissible(row)
        self.row=row;self.A,self.w=A,w=arrays(row)
        self.S=sparse.csr_matrix(A);self.N=sum(row["units"])
        self.u=np.array(row["units"],dtype=np.int64)
        self.deg=self.S.astype(np.int64)@self.u
        self.i,self.j=np.nonzero(np.triu(A))
        o=np.argsort(self.deg);med=self.deg[o[np.searchsorted(2*np.cumsum(self.u[o]),self.N)]]
        self.d=(self.deg-med)/self.N
        self.L=F(int(abs(self.deg-med)@self.u),2*self.N**2)
        D=A@w; order=np.argsort(D)
        median=D[order[np.searchsorted(np.cumsum(w[order]),.5)]]
        self.Lf=float(w@abs(D-median)/2) if self.L else 0
        self.B=A-np.outer(D-median,D-median)/self.Lf if self.L else A
        # The curvature is independent of the current masses on a fixed face.
        @lru_cache(maxsize=8192)
        def local(key,corrected):
            U=np.frombuffer(key,dtype=np.intp)
            mat=self.B if corrected else self.A
            h=tangent(mat[np.ix_(U,U)],w[U],w[U]/2,1)[0]
            aq=float(h@(A[np.ix_(U,U)]@h))
            dq=float((self.d[U]@h)**2/self.Lf) if self.L else 0.
            return h,aq,dq
        self.local=local
    def pval(self,f):
        e=float(f@(self.S@f))/2;y=float(self.d@(f-self.w/2))
        return e-y/2-(y*y/(2*self.Lf) if self.L else 0)
    def forks(self,f,corr):
        w=self.w;U=np.flatnonzero((f>TOL)&(w-f>TOL))
        if len(U)<2:return
        h,aq,dq=self.local(U.tobytes(),corr)
        x=f[U];v=w[U];pos=h>1e-13;neg=h< -1e-13
        a=min(min((v[pos]-x[pos])/h[pos]),min(-x[neg]/h[neg]))
        b=min(min(x[pos]/h[pos]),min((x[neg]-v[neg])/h[neg]))
        fs=[]
        for t in (a,-b):
            y=f.copy();y[U]+=t*h;y[abs(y)<TOL]=0;y[abs(y-w)<TOL]=w[abs(y-w)<TOL]
            assert min(y)>-TOL and min(w-y)>-TOL and abs(y.sum()-.5)<2e-8
            fs.append(y)
        return *fs,b/(a+b),-a*b*aq/2,a*b*dq/2
    def leaf(self,f):
        x=np.rint(f*(2*self.N)).astype(np.int64)
        assert np.max(abs(f-x/(2*self.N)))<1e-7 and x.sum()==self.N and np.all((0<=x)&(x<=2*self.u))
        e=F(int(x[self.i]@x[self.j]),4*self.N*self.N)
        y=F(int(self.deg@(x-self.u)),2*self.N*self.N)
        p=e-y/2-(y*y/(2*self.L) if self.L else 0)
        return p,min(e,e-y),e,x
    def greedy(self,f,corr):
        a=d=0
        while (v:=self.forks(f,corr)) is not None:
            pos,neg,_,q,r=v;a+=q;d+=r
            val=self.pval if corr else lambda x:float(x@(self.S@x))/2
            f=pos if val(pos)<=val(neg)+1e-14 else neg
        p,m,e,x=self.leaf(f)
        return str(m if corr else e),[a,d],x.tolist()
    def mart(self,f,rng):
        if (v:=self.forks(f,True)) is None:
            p,m,_,_=self.leaf(f);return np.array([float(p),float(m),0.,0.]),1
        left,right,prob,q,r=v
        if rng is None:
            a,n=self.mart(left,None);b,k=self.mart(right,None);res=prob*a+(1-prob)*b
        else:
            res,n=self.mart(left if rng.random()<prob else right,rng);k=0
        res[2:]+=[q,r];return res,n+k
    def evaluate(self,N,seed,tree=True):
        w=self.w;g,ab,x=self.greedy(w/2,True);_,f=clip_path(self.A,w)
        h={}
        for corr,key in ((True,"H1star"),(False,"H1G1")):
            h[key]=min([self.greedy(y,corr) for y in (f,w-f)],key=lambda r:F(r[0]))
        if tree and len(w)<=10:
            mu,n=self.mart(w/2,None);err=[0,0];samples=None
            assert abs(self.pval(w/2)-mu[0]-mu[2]-mu[3])<1e-7
        else:
            rng=np.random.default_rng(seed);sample=np.stack([self.mart(w/2,rng)[0] for _ in range(N)])
            mu=sample.mean(axis=0);err=(sample.std(axis=0,ddof=1)/math.sqrt(N))[:2].tolist();n=N
            samples=sample[:,:2].tolist()
        self.local.cache_clear()
        return dict(name=self.row["name"],n=len(w),L=str(self.L),Gstar=g,H1star=h["H1star"][0],H1G1=h["H1G1"][0],
                    MP=mu[0],Mmin=mu[1],se=err,leaves=n,tree=tree and len(w)<=10,samples=samples,
                    greedy_discount=ab,expected_discount=mu[2:].tolist(),witnesses=[x,h["H1star"][2],h["H1G1"][2]])
def score(v):return float(F(str(v)))
def bank():
    file="r2_bank.jsonl";fp=P/file
    done={json.loads(s)["name"] for s in fp.read_text().splitlines()} if fp.exists() else set()
    for i,r in sorted(enumerate(oldrows()),key=lambda z:len(z[1]["units"])):
        if r["name"] not in done:append(file,Model(r).evaluate(128,29100+i))
if __name__=="__main__" and sys.argv[1]=="bank":bank()
