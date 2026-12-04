import os
for v in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'): os.environ[v]='1'
from pathlib import Path
from fractions import Fraction as F
import itertools,json,sys,hashlib
work=Path(__file__).resolve().parent
sys.path.insert(0,str(work.parents[1]/'structural'))
from verify_structural import named,true_beta
out={}
for name,G in named().items():
    n=len(G);V=set(range(n));edges=[(i,j) for i,j in itertools.combinations(range(n),2) if G[i][j]]
    inds=[set(k for k in range(n) if s>>k&1) for s in range(1<<n) if all(not(s>>i&1 and s>>j&1) for i,j in edges)]
    records=[]
    for weights in ([1]*n,[2+(7*i+2)%13 for i in range(n)]):
        total=sum(weights);w=[F(k,total) for k in weights];alpha=max(sum(w[k] for k in z) for z in inds);b=true_beta(G,weights)
        costs=lambda f:sum(f[i]*f[j] for i,j in edges)
        count=0;gain=0;lowest=None
        for ri in range(n):
            for A0,B0 in edges[:8]:
                A={A0};B={B0};X={k for k in V-A-B if G[ri][k]};m=sum(w[j] for j in X)
                if m>=F(1,2):continue
                x=w[A0];y=w[B0];q=[y*w[j]*int(j in A)-x*w[j]*int(j in B) for j in V]
                D=[w[j]*int(j not in X) for j in V];base=costs(D)-4*b*(1-m)**2
                gam=(1-2*m)/max(x,y);e=w[A0]*w[B0];lin=sum(D[i]*q[j]+D[j]*q[i] for i,j in edges)
                assert sum(q)==0 and costs(q)==-x*y*e
                for sign in (-1,1):
                    f=[(s+sign*gam*t)/(2*(1-m)) for s,t in zip(D,q)]
                    assert sum(f)==F(1,2) and all(0<=a<=v for a,v in zip(f,w))
                    bill=base+sign*gam*lin-gam**2*x*y*e
                    assert bill==4*(1-m)**2*(costs(f)-b)>=0
                    comp=[v-a for a,v in zip(f,w)];assert sum(comp)==F(1,2) and costs(comp)>=b
                    if bill<base:gain+=1
                    count+=1;lowest=bill if lowest is None else min(bill,lowest)
        records.append(dict(b=str(b),alpha=str(alpha),min_slack=str(lowest),cases=count,strict_improvements=gain))
    out[name]=records
p=work/'upt_transport_physical.json';p.write_text(json.dumps(out,indent=2)+'\n','utf8')
print(sum(x['cases'] for r in out.values() for x in r),sum(x['strict_improvements'] for r in out.values() for x in r),hashlib.sha256(p.read_bytes()).hexdigest())
