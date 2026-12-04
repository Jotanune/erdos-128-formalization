"""Audit disjoint iid four-samples, dual dependencies, and the 22-bin frozen interval."""
import os
for opt in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[opt] = "1"
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
import math, json, hashlib, itertools, sys
HERE = Path(__file__).resolve().parent
H = HERE.parents[1]
REL = H/'ENTREGA_489/world_239d10000'
C = H/'c4_master'
A = C/'anchors'
SEAL = '2bdebaa4573ae228d2d1ee9a347196926789d118b5fbc3835f8f8cc8155ea27d'
get = lambda p:json.loads(p.read_bytes())
sha = lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def emit(name,data):
    (HERE/name).write_text(json.dumps(data,default=str,indent=2),encoding='utf-8')
def matrix(mask,n):
    adj=[[0]*n for _ in range(n)]
    for k,(u,v) in enumerate(itertools.combinations(range(n),2)):
        adj[u][v]=adj[v][u]=(mask>>k)&1
    return adj
def ds(A,S):
    return tuple(sorted(sum(A[i][j] for j in S) for i in S))
def degreeindex():
    sys.path.insert(0,str(H/'sources/second/verify'))
    from verify_zero_float import gen_tf_graphs_up_to
    g=gen_tf_graphs_up_to(4)[4][1]
    result={ds(A,range(4)):idx for idx,A in enumerate(g)}
    assert len(result)==7
    return result
def independent_columns():
    a=get(A/(SEAL+'.json'));low,high=map(F,a['bounds']);idx=degreeindex()
    vals=a['contrast']; tab=get(H/'audit/bridge_tables.json')
    result=[]
    for mask in tab['graph8_masks']:
        adj=matrix(mask,8)
        f={s:vals[idx[ds(adj,s)]] for s in itertools.combinations(range(8),4)}
        mean=F(sum(f.values()),70)
        comp={s:tuple(x for x in range(8) if x not in s) for s in f}
        mixed=F(sum((v-low)*(high-f[comp[s]]) for s,v in f.items()),70)
        result.append((low-mean,mean-high,mixed))
    return list(zip(*result))
def physical():
    a=get(A/(SEAL+'.json')); L,U=map(F,a['bounds']);v=a['contrast'];idx=degreeindex()
    n=5;adj=[[int((i-j)%5 in (1,4)) for i in range(5)] for j in range(5)]
    out=[]
    for w in ([1,1,1,1,1],[0,2,1,4,3],[7,2,5,4,1]):
        def mass(S):
            return math.factorial(len(S))*math.prod(w[i] for i in S)//math.prod(math.factorial(k) for k in Counter(S).values())
        m=sum(mass(S)*v[idx[ds(adj,S)]] for S in itertools.combinations_with_replacement(range(n),4))/F(sum(w)**4)
        scores=F(0);k=0
        for S in itertools.combinations_with_replacement(range(n),8):
            wt=mass(S)
            if wt==0:continue
            for P in itertools.combinations(range(8),4):
                first=tuple(S[i] for i in P);second=tuple(S[i] for i in range(8) if i not in P)
                scores+=wt*(v[idx[ds(adj,first)]]-L)*(U-v[idx[ds(adj,second)]])
                k+=1
        exact=scores/(70*sum(w)**8);assert exact==(m-L)*(U-m)
        out.append(dict(weights=w,mean=m,splits=k,residual=0))
    return out
def chain():
    path=REL/'FREEZE.json';r=get(path);assert F(r['target'])==F(239,10000)
    for k,v in r['dependencies'].items():
        assert sha(REL/'dependencies'/k)==v, k
    for k,v in r['files'].items():assert sha(REL/k)==v, k
    a=get(A/(SEAL+'.json'));assert sha(A/(SEAL+'.json'))==SEAL
    l,u=map(F,a['bounds']);vv='.'.join(map(str,a['contrast']));pkg=[]
    for side,sg,cap in [('negative',-1,-l),('positive',1,u)]:
        rr=a[side];q=A/rr['source'];qc=H/'c2_marked'/rr['counter'];d=get(q);c=get(qc)
        assert [F(d[k]) for k in ('b','lo','hi','minimum_cut_cost')]==[F(a[k]) for k in ('b','lo','hi','I')]
        assert sha(q)==rr['sha']==c['dual_sha'] and sha(qc)==rr['replay_sha']
        cond=[(key,x) for key,x in d['active_rows'] if key[0].startswith(('OB4_','LIFT4_'))]
        assert cond==[(['OB4_'+str(sg)+'_'+vv+'_'+str(cap)],'1')]
        assert all(F(w)>0 for _,w in d['active_rows'])
        cols=list(map(F,d['columns']));assert max(cols)==F(d['exact'])==F(c['certified_max'])<0
        assert cols==list(map(F,c['columns'])) and len(cols)==410 and c['differences']==0
        pkg.append(dict(sign=sg,price=cap,max=max(cols),strict_improved_endpoint=sg*(cap+max(cols)),families=Counter(k[0].split('_')[0] for k,_ in d['active_rows']),n=len(d['active_rows'])))
    assert not r['holes'];last=8*F(r['target']);floorbins=Counter();active=[]
    for n,z in enumerate(r['bins']):
        l,u,b=map(F,[z['lo'],z['hi'],z['source_b']]);assert l==last<u and b<=F(r['target']);last=u
        pf=H/z['proof'];rc=H/z['replay'];d=get(pf);c=get(rc)
        assert sha(pf)==z['dual_sha']==c['dual_sha'] and sha(rc)==z['replay_sha']
        assert d['columns']==c['columns'] and len(d['columns'])==410 and max(map(F,d['columns']))==F(z['maximum'])<0
        assert (F(d['lo']),F(d['hi']),F(d['b']))==(l,u,b)
        I=F(z['floor']) if z['floor'] else None
        if I:
            if I==F(1,25):assert u<=F(151,500)
            elif I==F(997,25000):assert u<=F(3197,10000)
            else:assert I==F(198749,5000000)
            assert F(d['minimum_cut_cost'])==I
        floorbins[str(I)]+=1
        for k,w in d['active_rows']:
            if k[0].startswith('LIFT4_'):
                assert k==['LIFT4_'+SEAL] and F(w)>0
                assert F(a['b'])<=b and F(a['lo'])<=l<u<=F(a['hi']) and I>=F(a['I'])
                active.append(dict(bin=n,w=w,interval=[l,u],floor=I))
    assert last==F(1,2) and len(active)==1
    return dict(release_sha=sha(path),dependencies_verified=len(r['dependencies']),files_verified=len(r['files']),intervals=len(r['bins']),host_ceilings=410*len(r['bins']),floor_counts=floorbins,anchors=pkg,lift=active,formal_status=r['full_graph_to_table_lean'])
if __name__=='__main__':
    cols=independent_columns();assert len(cols)==3 and all(len(c)==410 for c in cols)
    doc=chain();doc['checksum_3_columns']=[hashlib.sha256('\n'.join(map(str,c)).encode()).hexdigest() for c in cols]
    doc['iid_controls']=physical()
    emit('lift239_audit.json',doc)
    print(doc['release_sha'],doc['floor_counts'],doc['iid_controls'])

