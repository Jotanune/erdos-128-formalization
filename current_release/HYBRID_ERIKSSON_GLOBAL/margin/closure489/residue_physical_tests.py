import os
for s in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS'): os.environ[s]='1'
from itertools import combinations
from fractions import Fraction as F
import json
from pathlib import Path
from hashlib import sha256
work=Path(__file__).resolve().parent
def graphs():
    cyc=lambda n: {tuple(sorted((i,(i+1)%n))) for i in range(n)}
    yield 'C5',5,cyc(5)
    vertices=list(combinations(range(5),2))
    yield 'Petersen',10,{(i,j) for i,j in combinations(range(10),2) if set(vertices[i]).isdisjoint(vertices[j])}
    yield 'Clebsch',16,{(i,j) for i,j in combinations(range(16),2) if (i^j).bit_count() in (1,4)}
    yield 'Wagner',8,cyc(8)|{(i,i+4) for i in range(4)}
    e=cyc(5)
    yield 'Groetzsch',11,e|{(u,5+v) for i,j in e for u,v in ((i,j),(j,i))}|{(5+i,10) for i in range(5)}
    yield 'C7',7,cyc(7)
    yield 'K2',2,{(0,1)}
def cuts(V,edges,w):
    if not V:return 0
    ix={v:i for i,v in enumerate(V)}
    # Take one side containing the first vertex. All integer costs count each edge once.
    inner=[(1<<ix[i],1<<ix[j],w[i]*w[j]) for i,j in edges if i in ix and j in ix]
    return min(sum(m for u,v,m in inner if bool(u&k)==bool(v&k)) for k in range(0,1<<len(V),2))
def one(n,E,w):
    W=sum(w);P=sum(w[u]*w[v] for u,v in E);I=cuts(tuple(range(n)),E,w)
    lower=(F(18421,520525),F(600,20821))
    upper=(F(49741,943525),F(-1200,37741))
    better=(F(443,12275),F(12,491))
    out={};zero=0
    def add(k,v):
        assert v>=0,(k,v)
        out[k]=min(v,out.get(k,v))
    def N(v):return {j if i==v else i for i,j in E if v in (i,j)}
    for u,v in E:
        X=N(u);Y=N(v);R=set(range(n))-X-Y
        assert X.isdisjoint(Y)
        assert not any(i in X and j in X or i in Y and j in Y for i,j in E)
        r=sum(w[i] for i in R);e=sum(w[i]*w[j] for i,j in E if {i,j}<=R)
        c=cuts(tuple(sorted(R)),E,w)
        cab=sum(w[i]*w[j] for i,j in E if (i in X and j in Y or i in Y and j in X))
        add('two_orientations',F(P-cab-e+2*c-2*I,W**2))
        for name,(a,d) in zip(('low','high','diluted'),(lower,upper,better)):
            add('price_'+name,(a*r*r+2*d*e-c)/(W*W))
            add('row_'+name,(P-cab-e+2*a*r*r+4*d*e-2*I)/(W*W))
        if not r:zero+=1;assert e==c==0;continue
        z=F(2*e,r*r);c0=F(c,r*r)
        D2=sum(F(w[i],r)*F(sum(w[j] for j in R&N(i)),r)**2 for i in R)
        add('jensen',D2-z*z);add('star_neighborhood',z/2-D2-c0)
        if z>=F(1243,5000):add('isolate_dilution',F(200,1243)*z-c0)
        if z<=F(1243,5000) or z>=F(3197,10000):add('BCL_tails',F(1,25)-c0)
    return dict(edges=len(E),zero_mass=zero,slacks={k:str(v) for k,v in out.items()})
report={G:{label:one(n,E,w) for label,w in [('balanced',[1]*n),('unbalanced',[2+((7*i+2)%13) for i in range(n)])]} for G,n,E in graphs()}
mods=['ResidueCuts','ResidueEnvelope','ResidueOrient','ResidueDilution','ResidueImproved']
hashes={}
for name in mods:
    for ex in ('lean','olean','log'):
        p=work/(name+'.'+ex)
        if ex=='log':
            assert 'depends on axioms: [propext, Classical.choice, Quot.sound]' in p.read_text('utf8')
        hashes[p.name]=sha256(p.read_bytes()).hexdigest()
result={'modules':hashes,'physical_examples':report,'total_rooted_unordered_edge_tests':sum(d['edges'] for g in report.values() for d in g.values()),'external':['BCL Theorem 1.2(a),(b),(c)'],'ferudun_used':False}
p=work/'residue_rows_FREEZE.json'
p.write_text(json.dumps(result,indent=2)+'\n','utf8')
print(result['total_rooted_unordered_edge_tests'],sha256(p.read_bytes()).hexdigest())
