from pathlib import Path
import os
for k in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS'): os.environ[k]='1'
from fractions import Fraction as F
import hashlib,json,itertools
h=Path(__file__).resolve().parent
def witnesses():
    def cycle(n):return {(i,(i+1)%n) for i in range(n)}
    c5=cycle(5)
    klein=[p for p in itertools.combinations(range(5),2)]
    petersen={(i,j) for i,A in enumerate(klein) for j,B in enumerate(klein[:i]) if set(A).isdisjoint(B)}
    clebsch={(i,i^x) for i in range(16) for x in (1,2,4,8,15)}
    gro=c5|{(u,v+5) for i,j in c5 for u,v in [(i,j),(j,i)]}|{(i+5,10) for i in range(5)}
    return {'C5':(5,c5),'Petersen':(10,petersen),'Clebsch':(16,clebsch),'Wagner':(8,cycle(8)|{(i,(i+4)%8) for i in range(8)}),'Grötzsch':(11,gro),'C7':(7,cycle(7))}
def check(n,edges,weights):
    adj=[0]*n
    for i,j in edges:
        assert i!=j
        adj[i]|=1<<j;adj[j]|=1<<i
    assert all(not(adj[i]&adj[j]) for i,j in edges)
    M=1<<n;size=sum(weights);mass=[0]*M;energy=[0]*M;full=M-1
    for p in range(1,M):
        q=p&(p-1);i=(p^q).bit_length()-1
        mass[p]=mass[q]+weights[i];energy[p]=energy[q]+weights[i]*mass[q&adj[i]]
    cost=min(energy[p]+energy[p^full] for p in range(M))
    half=float('inf')
    for p in range(M):
        residual=size-2*mass[p]
        if residual<0:continue
        if residual==0:half=min(half,4*energy[p]);continue
        q=p^full
        while q:
            r=q&(q-1);i=(q^r).bit_length()-1;q=r
            if residual<=2*weights[i]:
                half=min(half,4*energy[p]+2*residual*mass[p&adj[i]])
    rho=F(2*energy[-1],size**2);i=F(cost,size**2);beta=F(half,4*size**2)
    assert i>F(1,25) or beta<=F(3,125)
    assert F(2486,10000)<rho<F(3197,10000) or i<=F(1,25)
    return dict(rho=rho,min_cut=i,beta=beta)
out={}
for name,(n,edges) in witnesses().items():
 for k,w in (('uniform',[1]*n),('skew',[1+(3*i)%7 for i in range(n)]),('boundary',[i%4 for i in range(n)])):
    out[name+'_'+k]=check(n,edges,w)
for edge in [F(2486,10000),F(3197,10000)]:
 n=2*edge.denominator
 out['endpoint_'+str(edge)]=check(3,[(0,1)],[n//2, int(edge*n),n//2-int(edge*n)])
 assert out['endpoint_'+str(edge)]['rho']==edge
rho=F(2*3,5**2);old=F(3,10);new=rho*30/29
assert rho<F(2486,10000)<old and new<F(2486,10000)
result=dict(source='Balogh–Clemen–Lidický, Max Cuts in Triangle-free Graphs, Theorem 1.2(b,c), arXiv:2103.14179v1',fractional_half_verification='All capped-simplex vertices. Two fractional coordinates allow a mass-preserving swap along which the energy is concave, so a minimum occurs at a vertex.',weighted_graphs=out,normalization_example=dict(graph='P4 plus isolated vertex',ordinary=old,hom=rho,ordinary_after_6_fold_blowup=new))
(h/'physical_checks.json').write_text(json.dumps(result,default=str,indent=2,ensure_ascii=False),encoding='utf-8')
print(len(out),'exact weighted examples')

