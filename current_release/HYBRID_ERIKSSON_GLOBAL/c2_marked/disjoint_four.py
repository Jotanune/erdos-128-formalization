"""Audit disjoint four-type probabilities, including their exact covariance and density-adjusted direction."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from c4_portfolio import slabs,ROOT,read,put,F,np,math
from itertools import combinations
from functools import lru_cache
import sys
@lru_cache(None)
def tables():
    gen=slabs.graphs();four=gen[4][1];eight=gen[8][1]
    def typ(g,vs):return tuple(sorted(sum(g[a][b] for b in vs) for a in vs))
    mapping={typ(s,range(4)):i for i,s in enumerate(four)};assert len(mapping)==7
    Q=np.zeros((410,7,7),dtype=np.int64)
    for k,g in enumerate(eight):
        for S in combinations(range(8),4):
            T=tuple(a for a in range(8) if a not in S)
            Q[k,mapping[typ(g,S)],mapping[typ(g,T)]]+=1
    assert np.array_equal(Q,Q.transpose(0,2,1)) and all(Q.sum(axis=(1,2))==70)
    ed=np.array([sum(sum(z) for z in G)//2 for G in four]);return Q,ed
def prior(tag):
    a=np.load(ROOT/(tag+"_primal.npz"))["primal"];p=[max(F(0),F.from_float(float(z))) for z in a]
    d=math.lcm(*(z.denominator for z in p));v=np.asarray([int(z*d) for z in p],dtype=object)
    return v,int(sum(v))
def probe(tag):
    T,e=tables();v,d=prior(tag);Mv=(v@T.reshape(410,-1).astype(object)).reshape(7,7)
    M=Mv*F(1,70*d);u=M.sum(axis=1);cov=M-np.outer(u,u)
    dens=np.sum(u*e)/6;var=(e@cov@e)/36
    # Remove also the constant-mass direction when choosing a contrast.
    g=np.ones((7,2));g[:,1]=e;U=np.linalg.qr(g,mode="complete")[0][:,2:]
    V=cov.astype(float);ev,vec=np.linalg.eigh(U.T@V@U);a=np.rint((U@vec[:,-1])*24).astype(int)
    a-=int(np.min(a));a//=math.gcd(*a);contrast=sum(u*a);vcontrast=a@cov@a
    # Schur complement removes every linear effect of density, rather than only the coordinate direction.
    r=e@cov@a/6;res=vcontrast-r*r/var if var>0 else None
    h,l=[F(s.replace("d","/")) for s in tag.split("_")[1:3]][::-1]
    out=dict(tag=tag,density=dens,density_box=[l,h],rho_variance=var,box_variance_max=(h-dens)*(dens-l),four_marginal=list(u),joint=M.tolist(),covariance=cov.tolist(),edge_counts=e.tolist(),contrast=a.tolist(),mean=contrast,contrast_variance=vcontrast,residual_after_regressing_on_density=res,primal_mass=list(map(int,v)),total=d)
    put(ROOT/(tag+"_disjoint_four.json"),out)
    print(tag,"rho",float(dens),"var",float(var),"residual",float(res) if res is not None else None,"v",a.tolist(),flush=True)
if __name__=="__main__":
    for tag in sys.argv[1:]:probe(tag)
