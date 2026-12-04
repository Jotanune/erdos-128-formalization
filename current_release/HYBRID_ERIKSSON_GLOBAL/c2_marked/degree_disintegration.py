"""Independent three-site probes over every five-site flag; localize the second degree moment."""
from pathlib import Path
import os,json,itertools,sys,math
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[k]="3"
from fractions import Fraction as F
import numpy as np
from itertools import combinations as c,permutations
from slabs import H,ME,read,store
def tables():
    from common2 import graphs
    G=graphs()
    fives=list(c(range(5),2));P=np.array(list(permutations(range(5))))
    lut=np.full(1024,-1,dtype=np.int16)
    for h,m in enumerate(G[5][1]):
        A=np.array(m);s=sum(A[P[:,i],P[:,j]]<<t for t,(i,j) in enumerate(fives));u=np.unique(s);assert np.all(lut[u]==-1);lut[u]=h
    counts=np.zeros((410,14,4),int)
    for h,m in enumerate(G[8][1]):
        A=np.array(m)
        for tri in c(range(8),3):
            f=sorted(set(range(8))-set(tri));flag=lut[sum(int(A[f[i],f[j]])<<t for t,(i,j) in enumerate(fives))]
            e=sum(A[i,j] for i,j in c(tri,2));assert 0<=e<=2 and flag>=0
            counts[h,flag]+=np.array([3,3*int(e==2),e,1])
    assert np.all(counts.sum(axis=1)[:,0]==168)
    # P(five=H and E(center,a)E(center,b)) = ordered wedge count / 168.
    # Of three unordered choices for the center of the unlabelled triple there is one for an induced P3.
    np.savez_compressed(ME/"degree_disintegration.npz",mass=counts[:,:,0],wedge=counts[:,:,1]//3,edge=counts[:,:,2])
    return counts[:,:,0],counts[:,:,1]//3,counts[:,:,2]
def verify():
    N,W,E=tables();assert np.all(W>=0) and np.all(W*2<=E) and np.all(E<=N)
    # Test each of the 14 independent wedge identities on a real weighted C5 by nondecreasing multisets.
    from collections import Counter
    g=lambda i,j:(i-j)%5 in (1,4)
    ww=[1,4,2,3,5];n=len(ww);P=np.array(list(permutations(range(5))));lut=np.full(1024,-1)
    from common2 import graphs
    for j,M in enumerate(graphs()[5][1]):
        A=np.array(M);t=sum(A[P[:,i],P[:,k]]<<b for b,(i,k) in enumerate(c(range(5),2)));lut[t]=j
    def ix(a):return lut[sum(int(g(a[i],a[j]))<<v for v,(i,j) in enumerate(c(range(5),2)))]
    def sample(k):
        for sites in itertools.combinations_with_replacement(range(n),k):
            yield sites,math.factorial(k)//math.prod(math.factorial(s) for s in Counter(sites).values())*math.prod(ww[i] for i in sites)
    p=np.zeros(14,dtype=object);actual=p.copy()
    for a,w in sample(5):p[ix(a)]+=w
    moments=sum(ww[i]*sum(ww[j] for j in range(n) if g(i,j))**2 for i in range(n))
    for a,w in sample(8):
        for tri in c(range(8),3):
            if sum(g(a[i],a[j]) for i,j in c(tri,2))==2:
                left=tuple(a[i] for i in range(8) if i not in tri);actual[ix(left)]+=w
    assert (actual==168*moments*p).all()
    store("degree_probe_gate.json",dict(types=410,marks=14,exact_iid_on_C5=14,residue=0,ordered_normalizer=168))
if __name__=="__main__":verify()

