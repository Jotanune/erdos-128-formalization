"""Third-party exact single-site marginal cap localized by a disjoint extension of a six-sample event."""
import os
for t in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):os.environ[t]='1'
from lift239_math import *
import numpy as np
from scipy.optimize import linprog
def rooted_counts(adj):
    n=len(adj);counts=Counter();outside=Counter()
    for S in itertools.combinations(range(n),6):
        E=sum(adj[i][j] for i,j in itertools.combinations(S,2))
        for v in S:
            deg=sum(adj[v][i] for i in S)
            counts[E,deg]+=1
            outside[E,deg]+=sum(adj[v][i] for i in range(n) if i not in S)
    return counts,outside
def columns(cp):
    masks=get(H/'audit/bridge_tables.json')['graph8_masks'];data=[rooted_counts(matrix(k,8)) for k in masks]
    labels=sorted(set.union(*(set(j) for j,k in data)))
    return labels,np.array([[F((2*cp*d[a]-e[a]),336) for a in labels] for d,e in data],dtype=object)
def run():
    a=get(A/(SEAL+'.json'));low,hi=map(F,a['bounds']);out=[]
    for cp,b in [(F(373,1000),F(19,800)),(F(93,250),F(239,10000))]:
        labels,m=columns(cp)
        for side,sg,cap in [('negative',-1,-low),('positive',1,hi)]:
            cert=get(A/a[side]['source']);base=np.array(list(map(F,cert['columns'])),dtype=object)
            scale=10**8;top=max(base);gr=m.astype(float);opt=linprog([0]*len(labels)+[1],A_ub=np.c_[gr,-np.ones(410)],b_ub=-((base-top)*scale).astype(float),bounds=[(0,None)]*len(labels)+[(None,None)],method='highs',options={'threads':1,'parallel':False})
            assert opt.success;weights=[max(F(0),F(float(k)).limit_denominator(10**9)/scale) for k in opt.x[:-1]]
            v=base.copy();keep=[]
            for key,coef,col in zip(labels,weights,m.T):
                assert coef>=0
                if coef:
                    keep.append([list(key),str(coef)]);v+=coef*col
            if max(v)>max(base):v=base.copy();keep=[]
            # Float optima can miss strict gains between rationally near-equal host prices.
            top=max(base);tight=[j for j,z in enumerate(base) if z==top]
            for k,cc in zip(labels,m.T):
                slope=max(cc[j] for j in tight)
                if slope>=0:continue
                steps=[(top-z)/(p-slope) for p,z in zip(cc,base) if p>slope]
                t=min(steps) if steps else F(1)
                val=top+t*slope
                if val<max(v):
                    proposal=base+t*cc;assert max(proposal)==val
                    v=proposal;keep=[[list(k),str(t)]]
            result=dict(side=side,scope=dict(beta=b,density=[a['lo'],a['hi']],cut=a['I'],alpha=cp),argmax=int(np.argmax(v)),maximum=max(v),gain=max(base)-max(v),endpoint=sg*(cap+max(v)),active=keep,prices=list(v))
            out.append(result);print(side,str(cp),len(labels),len(keep),float(result['gain']),float(result['endpoint']),flush=True)
    emit('lift239_degree_range.json',out)
if __name__=='__main__':run()

