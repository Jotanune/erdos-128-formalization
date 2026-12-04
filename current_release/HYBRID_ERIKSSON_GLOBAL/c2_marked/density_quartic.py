"""Separate exact degree-four density moments in a scaled basis on a physical density interval."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from fractions import Fraction as F
import itertools,math,sys
from functools import lru_cache
import numpy as np
from disjoint_four import ROOT,slabs,prior,put
from range_four_check import names

@lru_cache(None)
def tables(ind=False):
    G=names.gen_tf_graphs_up_to(8)[8][1] if ind else slabs.graphs()[8][1]
    if ind:
        # Count powers by fixing a uniform perfect matching, then its first k pairs.
        def perfect(rem):
            if not rem:
                yield ();return
            a=rem[0]
            for j in range(1,len(rem)):
                for tail in perfect(rem[1:j]+rem[j+1:]):yield ((a,rem[j]),)+tail
        allsets=list(perfect(tuple(range(8))))
        assert len(allsets)==105
        A=[]
        for g in G:
            hist=[sum(g[a][b] for a,b in p) for p in allsets]
            A.append([F(sum(math.comb(t,k) for t in hist),105*math.comb(4,k)) for k in range(5)])
        return np.asarray(A,dtype=object)
    A=[]
    for g in G:
        @lru_cache(None)
        def poly(rem):
            if not rem:return (1,)
            i=rem[0];out=list(poly(rem[1:]))+[0]
            for j in range(1,len(rem)):
                if g[i][rem[j]]:
                    for k,n in enumerate(poly(rem[1:j]+rem[j+1:])):out[k+1]+=n
            return tuple(out)
        vals=poly(tuple(range(8)))
        A.append([F(vals[k],math.factorial(8)//(math.factorial(8-2*k)*2**k*math.factorial(k))) for k in range(5)])
    return np.asarray(A,dtype=object)

def prod(x,y):
    z=[F(0)]*(len(x)+len(y)-1)
    for i,a in enumerate(x):
        for j,b in enumerate(y):z[i+j]+=a*b
    return z
def scalar_poly(key,l,h):
    assert l<h
    _,mode,v=key.split("_");v=list(map(int,v.split(".")));assert mode in ("A","B") and len(v)==(3 if mode=="A" else 2) and any(v)
    q=prod(v,v)
    if mode=="B":q=prod(q,[0,1,-1])
    out=[F(0)]*5
    for i,c in enumerate(q):
        for j in range(i+1):out[j]+=c*math.comb(i,j)*(-l)**(i-j)/(h-l)**i
    return out

@lru_cache(None)
def checked(key,l,h):return tables(True)@np.asarray(scalar_poly(key,l,h),dtype=object)
@lru_cache(None)
def row(key,l,h):
    raw=tables(False)@np.asarray(scalar_poly(key,l,h),dtype=object)
    d=math.lcm(*(z.denominator for z in raw));return key,np.array([int(x*d) for x in raw],dtype=object),d
def stem(mode,vec):return "HQ4_"+mode+"_"+".".join(map(str,vec))
def base():
    for v in ((0,0,1),(1,-4,4),(1,-2,1),(0,1,-1),(0,1,0),(1,-1,0)):
        yield stem("A",v)
    for v in ((1,0),(0,1),(1,-1),(1,-2)):yield stem("B",v)

def directions(p,l,h):
    m0=p@tables(False)
    m=np.asarray([sum(m0[j]*math.comb(i,j)*(-l)**(i-j) for j in range(i+1))/(h-l)**i for i in range(5)])
    for mode,n in (("A",3),("B",2)):
        M=np.array([[m[i+j] if mode=="A" else m[i+j+1]-m[i+j+2] for j in range(n)] for i in range(n)],dtype=object)
        lam,V=np.linalg.eigh(M.astype(float))
        for w,v in zip(lam,V.T):
            if w>=0:continue
            u=np.rint(v/max(abs(v))*50000).astype(int);g=math.gcd(*u);u//=g
            if u[np.flatnonzero(u)[0]]<0:u=-u
            if u@M@u<0:yield stem(mode,u.tolist())
def propose_float(p,l,h):
    # Reconstruct a valid probability only for selecting directions, not for granting certificates.
    den=10**14;mass=[max(0,int(round(float(z)*den))) for z in p];den=sum(mass)
    return list(directions(np.array([F(t,den) for t in mass],dtype=object),l,h))
def gate(tag):
    l,h=map(lambda v:F(v.replace("d","/")),tag.split("_")[1:3])
    mass,d=prior(tag);p=mass*F(1,d);assert np.array_equal(tables(),tables(True))
    tests=[]
    for k in sorted(set(base())|set(directions(p,l,h))):
        _,v,den=row(k,l,h);actual=checked(k,l,h)
        assert np.array_equal(v*F(1,den),actual)
        signed=p@actual;sc=max(abs(x) for x in actual);tests.append(dict(key=k,price=signed,normalized=signed/sc))
    tests.sort(key=lambda z:z["normalized"]);put(ROOT/(tag+"_quartic_gate.json"),dict(domain=[l,h],matching_counts=2050,rows=tests,comparisons=410*len(tests)))
    print(tag,"rank",tests[0]["key"],float(tests[0]["normalized"]),sum(r["price"]<0 for r in tests),"negative",flush=True)
if __name__=="__main__":
    for tag in sys.argv[1:]:gate(tag)
