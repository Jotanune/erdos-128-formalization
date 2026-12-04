"""Independent exact order-eight column oracle for ARMS, BAL, CUB, FCUB and RATES.

Inputs lo,hi are directed edge densities. Starts from the underlying adjacency matrices; all caches
hold independently enumerated root embeddings or their moments. No producer primitive is read.
"""
from audit_fraction import *
from fractions import Fraction as Q
from functools import lru_cache
import numpy as np
from replay_fcub import coefficients as cubic_parameters
import itertools,math
@lru_cache(maxsize=1)
def types():return gen_tf_graphs_up_to(8)
@lru_cache(maxsize=15)
def embeddings(t,h):
    G=types();ref=G[t][1][h];assert h>=0
    allowed=masklist(ref);index={v:i for i,v in enumerate(allowed)};lg=rootmaps(ref)
    host=[];flags=[];ed=[];m=8-t
    for ix,A in enumerate(G[8][1]):
        for S in itertools.combinations(range(8),t):
            p=lg.get(key(A,S),())
            if not p:continue
            B=tuple(x for x in range(8) if x not in S)
            B_edges=tuple(A[B[i]][B[j]] for i,j in itertools.combinations(range(m),2))
            for perm in p:
                R=tuple(S[j] for j in perm)
                flags.append(tuple(index[sum(A[x][u]<<j for j,u in enumerate(R))] for x in B))
                ed.append(B_edges);host.append(ix)
    return np.array(host,dtype=np.int16),np.array(flags,dtype=np.int8),np.array(ed,dtype=np.int8).T
@lru_cache(maxsize=1024)
def moments(t,h,v,d):
    assert t in (4,5) and 1<=d<=1000 and all(abs(x)<=d for x in v)
    assert len(v)==len(masklist(types()[t][1][h]))
    host,flag,edge=embeddings(t,h);x=np.array(v,dtype=np.int64)[flag];m=8-t
    f=math.factorial(m-2);g=math.factorial(m-3);m2=(x*x).sum(axis=1);w=x.sum(axis=1)
    n=len(host);M=np.zeros((10,n),dtype=np.int64);M[0]=4*math.factorial(m)*d**3
    M[3]=4*f*d*(w*w-m2);M[8]=4*math.factorial(m-1)*d*d*w
    M[9]=4*g*(w**3-3*w*m2+2*(x**3).sum(axis=1))
    for (i,j),e in zip(itertools.combinations(range(m),2),edge):
        e=e.astype(np.int64);a,b=x[:,i],x[:,j];rem=w-a-b
        M[1]+=4*f*d**3*e.astype(np.int64)
        M[2]+=2*f*d*e*(d*d+a*b);M[4]+=2*f*d*d*e*(a+b)
        M[5]+=4*g*d*d*e*rem;M[6]+=2*g*d*e*(a+b)*rem
        if t==4:M[7]+=4*d*e*(rem*rem-m2+a*a+b*b)
    vals=np.empty((10,410),dtype=np.int64)
    for i,arr in enumerate(M):
        counts=np.zeros(410,dtype=np.int64);np.add.at(counts,host,arr);vals[i]=counts
    return vals
def decode(n,b,lo,hi):
    assert 0<=4*b<=lo/2<hi/2<=Q(1,4)
    fam=n.split("_",1)[0];r=n.split("_")
    if fam in ("CUB","FCUB"):
        if fam=="CUB":
            _,h,ell,a,k,j,sign=r;assert set(sign)<={"+","-"}
            n="_".join(["FCUB",h,ell,a,k,j,"1",".".join("1" if s=="+" else "-1" for s in sign)])
        h,v,d,c=cubic_parameters(n,b,lo,hi)
        return 5,h,v,d,c
    if fam=="RATES":
        _,t,h,ell,a,k,d,ss=r;t,h,a,k,d=map(int,(t,h,a,k,d));v=tuple(map(int,ss.split(",")))
    elif fam in ("ARMS","BAL"):
        if fam=="ARMS":_,t,h,ell,a,k,ss=r;t=int(t)
        else:_,h,ell,a,k,ss=r;t=5
        h,a,k=map(int,(h,a,k));d=1;assert set(ss)<={"+","-"};v=tuple(1 if j=="+" else -1 for j in ss)
    else:raise KeyError(n)
    ell=Q(ell);H=hi/2;L=lo/2;assert ell>0 and abs(a)<=1 and abs(a)+abs(1+k)<=2
    if fam=="BAL" or (fam=="RATES" and t==5):
        c=coeff_bal(b,ell,a,k,L,H)+[Q(0)]*3
    else:
        z=1/(2*ell)-k
        c=list(map(Q,[-2*b*(1+ell),ell/2,1,-2*b*(1+1/ell),a,-a,k,z,0,0]))
        if t==5:c[3]+=c[7]*(H if c[7]>=0 else 4*b);c[7]=0
    return t,h,v,d,c
@lru_cache(maxsize=4096)
def verified_column(key,b,lo,hi):
    t,h,v,d,co=decode(key,Q(b),Q(lo),Q(hi))
    assert 0<=h<len(types()[t][1])
    vms=moments(t,h,v,d)
    mult=math.lcm(*(x.denominator for x in co));den=mult*4*math.factorial(8)*d**3
    raw=np.array([int(x*mult) for x in co],dtype=object)@vms.astype(object)
    return [Q(int(x),den) for x in raw]


