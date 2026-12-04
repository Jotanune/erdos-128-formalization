"""Independent exact checks of both projections, the density intervals, and each lift.
No LP package or discovery code used. Source pickles require NumPy/SciPy to deserialize.
"""
import os
for v in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):os.environ[v]='1'
import gzip,hashlib,itertools,json,math,pickle
from pathlib import Path
from functools import lru_cache
from fractions import Fraction as F
here=Path(__file__).resolve().parent;base=here.parent.parent;arch=base/'agent_489_boxes'
def read(p):return json.loads(Path(p).read_bytes())
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def getpk(p):
    with gzip.open(p) as f:return pickle.load(f)
def prep(n):
    v=tuple(range(n));p=list(itertools.combinations(v,2));return p,{e:k for k,e in enumerate(p)}
pairs,inv=prep(6);pair8,inv8=prep(8)
@lru_cache(None)
def canonical(g):
    adj=[[0]*6 for _ in range(6)]
    for i,(a,b) in enumerate(pairs):adj[a][b]=adj[b][a]=int((g>>i)&1)
    groups={}
    for v,row in enumerate(adj):groups.setdefault(sum(row),[]).append(v)
    perm=itertools.product(*(itertools.permutations(groups[d]) for d in sorted(groups)))
    return min(sum(adj[s[a]][s[b]]<<i for i,(a,b) in enumerate(pairs)) for pp in perm for s in [sum(pp,())])
def subtype(mask,sel):
    return sum(((mask>>inv8[sel[a],sel[b]])&1)<<i for i,(a,b) in enumerate(pairs))
tab=read(here/'bridge_tables.json');g6=tab['graph6_masks'];g8=tab['graph8_masks']; pi=tab['color_to_plain']
index={canonical(mask):i for i,mask in enumerate(g6)}; assert len(index)==38
import sys
sys.path.insert(0,str(here.parent/'sources'/'second'/'verify'))
from verify_zero_float import gen_tf_graphs_up_to
source_graphs=gen_tf_graphs_up_to(8)
for order,lst,pairs_n in [(6,g6,pairs),(8,g8,pair8)]:
    assert [sum(A[a][b]<<i for i,(a,b) in enumerate(pairs_n)) for A in source_graphs[order][1]]==lst
graphs=getpk(arch/'round3_base.pkl.gz')['graphs']
colmask=[sum(((a[i]>>j)&1)<<k for k,(i,j) in enumerate(pairs)) for a,c in graphs]
assert tab['color_masks']==colmask and all(index[canonical(m)]==j for m,j in zip(colmask,pi))
P=[];E=[]
for mask,nn,ee in zip(g8,tab['counts'],tab['edges']):
    n=[0]*38;e=[0]*38
    for sel in itertools.combinations(range(8),6):
        u,v=(i for i in range(8) if i not in sel);a=index[canonical(subtype(mask,sel))]
        n[a]+=1;e[a]+=(mask>>inv8[u,v])&1
    assert nn==n and ee==e and sum(n)==28
    P.append(n);E.append(e)
cols=[F(t) for t in read(here.parent/'global'/'archival_columns.json')['cap_target']['columns']]
parts=getpk(here.parent/'global'/'components_cap_target.pkl.gz')
assert [sum(q) for q in zip(*parts.values())]==cols
I=read(here/'bridge_adversaries.json');rows=read(here/'bridge_rows.json')
owner=getpk(arch/'round3_features.pkl.gz')['owner'].tolist()
cases=read(arch/'round4_cases.json');pend=read(arch/'pending_123.json');atoms={r['parent']:r['box'] for r in read(arch/'round2_atoms_6.json')}
e6=[F(v.bit_count(),15) for v in g6]
res=[]
for fn,u in rows.items():
    d=I[fn];w=read(arch/fn);keys=w['id'];assert d['box']==(cases[keys]['box'] if fn.startswith('round4') else atoms[keys] if '.' in keys else pend[int(keys)][0])
    q=[F(0)]*38
    for n,j in zip(w['lambda_num'],owner):q[pi[j]]+=F(n,w['den'])
    assert sum(q)==1 and q==list(map(F,d['p6']))
    r=sum(x*y for x,y in zip(e6,q)); assert r==F(u['p_density'])
    box=[[F(x) for x in pair] for pair in d['box']]
    C=[box[0][0]*(1-box[0][0])*box[3][0],min(box[0][1],F(4339,10000))*(1-min(box[0][1],F(4339,10000)))*box[3][1]]
    if w.get('C'): C=[max(C[0],F(w['C'][0])),min(C[1],F(w['C'][1]))]
    band=[max(F(151,500),2*(max(F(411,10000),box[2][0])+C[0])),min(F(3197,10000),2*(box[2][1]+C[1]))]
    assert list(map(F,u['box_density']))==band
    cert=u['cert'];lo,hi=F(cert['lo']),F(cert['hi']);assert band[0]<=lo<=r<=hi<=band[1] and lo<hi
    y=list(map(F,cert['y']));g=F(0); aa=[F(0)]*38;bb=aa.copy();rr=[]
    for (kind,i),t in cert['multipliers']:
        t=F(t);assert t>=0
        if kind=='l':aa[i]+=t
        elif kind=='u':bb[i]+=t
        elif kind=='g':g+=t
        else: assert kind=='f' and i in parts;rr.append((parts[i],t))
    gaps=[]
    for j,(n,e) in enumerate(zip(P,E)):
        lhs=sum(z*k for z,k in zip(y,n))/28
        lower=sum(t*(z-lo*m) for t,z,m in zip(aa,e,n))/28
        upper=sum(t*(hi*m-z) for t,z,m in zip(bb,e,n))/28
        rhs=lower+upper+g*cols[j]+sum(v[j]*t for v,t in rr)
        gaps.append(lhs-rhs)
    assert min(gaps)>=0
    val=sum(t*z for t,z in zip(y,q));assert val==F(cert['expected']) and val<0
    res.append(dict(witness=fn,interval=[str(lo),str(hi)],width=str(hi-lo),physical_entire_box=band==[lo,hi],min_column_slack=str(min(gaps)),own_expectation=str(val)))
full=sum(z['physical_entire_box'] for z in res)
paths=['bridge_tables.json','bridge_adversaries.json','bridge_rows.json','bridge_separators.json','bridge_density.json','bridge_lift.lean','bridge_lean.log','bridge_REPORT.md','bridge_verify.py','bridge_widen.py','bridge_tables.py','bridge_lp.py']
sources=['../global/components_cap_target.pkl.gz','../global/archival_columns.json','../../agent_489_boxes/round3_base.pkl.gz','../../agent_489_boxes/round3_features.pkl.gz','../regional/frontier.json','../regional/adversaries.json']
report=dict(checked_witnesses=len(res),checked_columns=len(res)*len(g8),witnesses_with_full_density_interval=full,localized=len(res)-full,uncolored_types=len(g6),colored_types=len(pi),hashes={p:sha(here/p) for p in paths+sources},results=res)
(here/'bridge_receipt.json').write_text(json.dumps(report,indent=2),encoding='utf-8')
print(len(res),'exact negatives;',full,'full intervals;',len(res)*len(g8),'verified inequalities')

