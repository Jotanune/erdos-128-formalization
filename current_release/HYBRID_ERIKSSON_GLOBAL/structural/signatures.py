"""Exact physical purchases for a fixed induced matching; all energies count an edge once."""
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[v]="1"
from fractions import Fraction as F
from itertools import product,combinations

SIG=tuple(product(range(3),repeat=2))
BLOCKS=((4,8),(5,7))   # (1,1)-(2,2), (1,2)-(2,1)
def allowed(i,j):
    return all(x==0 or x!=y for x,y in zip(SIG[i],SIG[j]))
def signature_data(G,w,roots):
    a,d,b,c=roots  # first edge a-d, second b-c
    assert len(set(roots))==4 and G[a][d] and G[b][c]
    assert not any(G[v][z] for v in (a,d) for z in (b,c))
    assert all(x>=0 for x in w) and sum(w)==1
    ids=[]
    for i in range(len(G)):
        assert G[i][a]+G[i][d]<=1 and G[i][b]+G[i][c]<=1
        ids.append(3*(G[i][a]+2*G[i][d])+G[i][b]+2*G[i][c])
    mass=[F(0)]*9;en=[[F(0)]*9 for _ in range(9)]
    for i,k in enumerate(ids):mass[k]+=w[i]
    for i,j in combinations(range(len(G)),2):
        if G[i][j]:
            u,v=sorted((ids[i],ids[j]));assert allowed(u,v)
            en[u][v]+=w[i]*w[j]
    return ids,mass,en
def getedge(en,i,j):return en[min(i,j)][max(i,j)]
def energy(en,x):
    return sum((getedge(en,i,j)*x[i]*x[j] for i in range(9) for j in range(i,9) if x[i] and x[j]),F(0))
def optimize_four(mass,en,quota=F(1,2)):
    inds=sum(BLOCKS,());total=sum(mass[i] for i in inds)
    if quota<0 or quota>total:return None
    x=[F(0)]*9;rest=quota;paid=[]
    for i,j in BLOCKS:
        if mass[j]>mass[i]:i,j=j,i
        z=min(rest,mass[i]);x[i]=z/mass[i] if mass[i] else F(0);rest-=z
        if mass[j]:paid.append((getedge(en,i,j)/mass[j],j))
    for _,j in sorted(paid):
        z=min(rest,mass[j]);x[j]=z/mass[j];rest-=z
    assert rest==0
    return energy(en,x),x
def optimize_nine(mass,en,quota=F(1,2)):
    if quota<0 or quota>sum(mass):return None
    idx=[i for i in range(1,9) if mass[i]]
    if not idx:
        x=[F(0)]*9;x[0]=quota/mass[0] if mass[0] else F(0)
        return energy(en,x),x
    best=None
    for j in idx:
        other=[i for i in idx if i!=j]
        for bits in range(1<<len(other)):
            used=[i for k,i in enumerate(other) if bits>>k&1]
            r=quota-sum(mass[i] for i in used)
            lo=max(0,r-mass[j]);hi=min(mass[0],r)
            if lo>hi:continue
            u0=sum(getedge(en,0,i) for i in used)
            uj=sum(getedge(en,j,i) for i in used)
            fixed=sum(getedge(en,i,k) for i,k in combinations(used,2))
            if mass[0]:
                a=en[0][0]/mass[0]**2-getedge(en,0,j)/(mass[0]*mass[j])
                b=u0/mass[0]-uj/mass[j]+r*getedge(en,0,j)/(mass[0]*mass[j])
            else:a=b=F(0)
            cand=[F(lo),F(hi)]
            if a>0 and lo< -b/(2*a)<hi:cand.append(-b/(2*a))
            for z in cand:
                val=fixed+uj*r/mass[j]+b*z+a*z*z
                if best is None or val<best[0]:
                    x=[F(0)]*9
                    for i in used:x[i]=F(1)
                    x[j]=(r-z)/mass[j];x[0]=z/mass[0] if mass[0] else F(0)
                    assert val==energy(en,x)
                    best=(val,x)
    assert best is not None
    return best
def centered_completion(mass,en,quarters,constant=F(163,500)):
    x=quarters;comp=[1-y for y in x]
    g=lambda s:max(F(0),s*s*en[0][0]-constant*s**3*mass[0]**2)
    return min(energy(en,x),energy(en,comp))-max(g(x[0]),g(comp[0]))
def fixed_mean_gain(p,a,b,edge):
    """Optimal anti-correlated physical transfer around mean fraction p in both sides."""
    if not a or not b:return F(0)
    return edge*min(p*p,(1-p)**2,p*(1-p)*min(a,b)/max(a,b))
def oriented_law(p,q,z):
    """Two block orientation bits with prescribed marginals. z=Pr(1,1)."""
    if not (0<=p<=1 and 0<=q<=1 and max(0,p+q-1)<=z<=min(p,q)):raise ValueError("outside Frechet interval")
    return [1-p-q+z,q-z,p-z,z]

