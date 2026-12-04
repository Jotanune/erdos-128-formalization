import os
for opt in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):os.environ[opt]="1"
from lift239_math import *
def payments(g,sel):
    res=Counter();N=len(g)
    for skip,ext,root in itertools.permutations(range(N),3):
        keep=[x for x in range(N) if x not in (ext,skip)]
        ev=sum(g[i][j] for i,j in itertools.combinations(keep,2)),sum(g[root][j] for j in keep)
        if ev in sel:res[ev,0]+=1;res[ev,1]+=g[root][ext]
    return res
def weighted_control(adj,w,p,cp):
    # Directly sample independent vertices with a fixed marked root, summing over the other five by occupancy.
    n=len(w);s=sum(w);d=[F(sum(z*a for z,a in zip(w,r)),s) for r in adj]
    ceiling=max(cp,max(d));out=F(0);count=0
    for root in range(n):
        for other in itertools.combinations_with_replacement(range(n),5):
            z=(root,)+other
            ev=(sum(adj[i][j] for i,j in itertools.combinations(z,2)),sum(adj[root][i] for i in other))
            if p==ev:
                rate=math.factorial(5)*w[root]*math.prod(w[i] for i in other)//math.prod(math.factorial(k) for k in Counter(other).values())
                out+=F(rate,s**6)*(ceiling-d[root]);count+=1
    assert out>=0;return dict(degree_cap=str(ceiling),trials=count,score=str(out))
def main():
    a=get(A/(SEAL+'.json'));r=get(HERE/'lift239_degree_range.json')
    keys={tuple(ev) for p in r for ev,t in p['active']};orders=get(H/'audit/bridge_tables.json')['graph8_masks']
    ledger=[payments(matrix(k,8),keys) for k in orders]
    tests=[]
    for p in r:
        side=p['side'];cap=F(p['scope']['alpha']);cert=get(A/a[side]['source']);base=list(map(F,cert['columns']));new=base.copy()
        for event,mu in p['active']:
            e=tuple(event);w=F(mu);assert w>=0
            new=[v+w*(cap*t[e,0]-t[e,1])/336 for v,t in zip(new,ledger)]
        assert new==list(map(F,p['prices'])) and max(new)<max(base) and p['gain']==str(max(base)-max(new))
        tests.append(dict(beta=p['scope']['beta'],side=side,gain=p['gain'],active=p['active'],residual=0))
    c5=[[int((i-j)%5 in (1,4)) for i in range(5)] for j in range(5)]
    control=[dict(event=q,weights=w,**weighted_control(c5,w,q,F(373,1000))) for q in sorted(keys) for w in ([1]*5,[0,3,7,5,1])]
    sys.path.insert(0,str(H/'structural'));from verify_structural import named
    physical=[]
    for name,g in named().items():
        n=len(g)
        for w in ([1]*n,[1+(j*7+1)%5 for j in range(n)]):
            ds=[F(sum(z*a for z,a in zip(w,r0)),sum(w)) for r0 in g]
            for alpha in (F(373,1000),F(93,250)):
                cp=max(alpha,max(ds));assert all(cp-t>=0 for t in ds)
                physical.append(dict(name=name,weights=w,requested_alpha=alpha,actual_degree_le_requested=max(ds)<=alpha,ceiling_enforced=cp,minimum_conditional_slack=cp-max(ds)))
    assert len(physical)==24 and any(v['actual_degree_le_requested'] for v in physical)
    emit('lift239_degree_replay.json',dict(host_prices=410*len(r),results=tests,physical_C5_controls=control,degree_controls=physical))
if __name__=='__main__':main()

