"""Independently identify a marked six-type by canonical labeling with the root first."""
import os
for opt in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]='1'
from lift239_math import *
from functools import lru_cache
import numpy as np
from site7_rows import cap_at,keys,row
PAIRS=list(itertools.combinations(range(6),2))
IDX={tuple(sorted(q)):k for k,q in enumerate(PAIRS)}
def pull(p):return tuple(1<<IDX[tuple(sorted((p[i],p[j])))] for i,j in PAIRS)
PERM={r:[pull((r,)+p) for p in itertools.permutations(set(range(6))-{r})] for r in range(6)}
@lru_cache(None)
def canonical(g,r):
    return min(sum((1<<j) for j,z in enumerate(p) if z&g) for p in PERM[r])
def run():
    data=get(H/'audit/bridge_tables.json');mp={}
    for t,g in enumerate(data['graph6_masks']):
        for r in range(6):
            key=canonical(g,r)
            if key not in mp:mp[key]=(t,r)
    ref=keys();lookup={}
    for k in ref:lookup[k]=np.zeros((2,410),dtype=np.int64)
    for i,mask in enumerate(data['graph8_masks']):
        g=matrix(mask,8)
        for omit,ext in itertools.permutations(range(8),2):
            s=[u for u in range(8) if u not in (omit,ext)]
            raw=sum((1<<j) for j,(a,b) in enumerate(PAIRS) if g[s[a]][s[b]])
            for r,u in enumerate(s):
                marked=mp[canonical(raw,r)];d=sum(g[u][v] for v in s)
                for k in ['DGE7_'+str(raw.bit_count())+'_'+str(d),'DGO7_'+str(marked[0])+'_'+str(marked[1])]:
                    lookup[k][0,i]+=1;lookup[k][1,i]+=g[u][ext]
    sums={}
    for b in (F(477,20000),F(191,8000)):
        cp=cap_at(b);assert 3*cp*cp/2-5*cp/4+F(9,32)<b and F(3,128)<b and F(1,3)<=cp<=F(3,8)
        for k in ref:
            a,n,d=row(k,b);z=lookup[k]
            assert a==k and np.all((cp.numerator*z[0]-cp.denominator*z[1])*d==n*(cp.denominator*336))
        sums[str(b)]=dict(cap=cp,lowerEnvelope=3*cp*cp/2-5*cp/4+F(9,32),families=Counter(k.split('_')[0] for k in ref),comparisons=410*len(ref),differences=0)
    ss=get(HERE/'site7_prices.json')
    for rec in ss.values():
        p=HERE/rec['snapshot'];assert sha(p)==rec['sha']
        with np.load(p) as z:arr=[max(F(0),F.from_float(float(u))) for u in z['primal']]
        den=max(v.denominator for v in arr);vec=np.array([int(v*den) for v in arr],dtype=object);assert rec['total']==sum(vec)
        for ts in rec['targets']:
            cap=F(ts['cap'])
            for family,stats in ts['statistics'].items():
                prices={k:F(int((z[0]*cap.numerator-z[1]*cap.denominator)@vec),336*cap.denominator*int(sum(vec))) for k,z in lookup.items() if k.startswith(family)}
                assert sorted(prices,key=prices.get)[0]==stats['minimum'][0] and min(prices.values())==F(stats['minimum'][1]) and sum(v<0 for v in prices.values())==stats['negatives']
    emit('site7_replay.json',dict(hosts=410,scopes=sums,snapshots=len(ss),physical_source='ParametricSignature.independent_cap_parametric plus AnchorMarkedDegree.conditional_degree_price'))
if __name__=='__main__':run()

