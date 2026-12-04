import os
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[key] = "3"
from round2_atoms import *
from round2_twosides import *
from collections import deque
def flow_test(atom):
    n=len(atom);src=2*n;dst=src+1;C=[[F(0)]*(2*n+2) for _ in range(2*n+2)]
    total=F(0)
    for i,(d,W,p) in enumerate(atom):
        C[src][i]=C[i+n][dst]=d*p;total+=d*p
        for j,(_,v,w) in enumerate(atom):
            if W+v<=1:C[i][n+j]=p*w
    sent=F(0)
    while True:
        pr={src:None};Q=deque([src])
        while Q and dst not in pr:
            u=Q.popleft()
            for v,cap in enumerate(C[u]):
                if cap>0 and v not in pr:pr[v]=u;Q.append(v)
        if dst not in pr:break
        path=[];v=dst
        while v!=src:u=pr[v];path.append((u,v));v=u
        val=min(C[u][v] for u,v in path)
        for u,v in path:C[u][v]-=val;C[v][u]+=val
        sent+=val
    return dict(required=total,maxflow=sent,deficit=total-sent,mincut_sources=[i for i in range(n) if i in pr],mincut_targets=[i for i in range(n) if n+i in pr])

def physical_check(law):
    atoms=law["atoms"];x,z,i,L=law["point"];y=1-x;q=(F(1,2)-x)/y
    b=tuple((v,v) for v in law["point"]);a,_=g.box_params(T,A,b);j=a["j"].lo;mu=j/y**2
    m=sum(p for d,W,p in atoms if W<=F(1,2))
    JU=mu-sum(d*p for d,W,p in atoms if W>F(1,2))
    sl=[]
    for t in (F(0),F(1,2),F(1)):
        profiles=[]
        if m>=q and m:profiles.append((t*q+(1-t)*q/m,t*q))
        if 1-m>=q and m<1:profiles.append((t*q,t*q+(1-t)*q/(1-m)))
        for l,h in profiles:
            f=lambda W:l if W<=F(1,2) else h
            edge=l*h*mu+l*(l-h)*JU
            sl.extend([j-T+y*y*(edge-sum(f(W)*d*p for d,W,p in atoms)), i-j-T+x*y*sum(f(W)*W*p for d,W,p in atoms)+y*y*edge])
    return dict(neighbour_transport=flow_test(atoms),rest_mass=m,paired_buy_min_slack=min(sl) if sl else None)

def bern_law(b,N=6,band=None,case=None,point_controls=False):
    from round2_edgecouple import sharpen
    fn=setup if band is None else sharpen(enriched_setup(*band),False)
    if case:
        from round2_neighbor import neighbour_setup
        fn=neighbour_setup(*band,*case,False)
    a,cells=fn(b,N)
    if not cells:return None
    if point_controls:
        cells=[(tag,poly,[(F(1),d,w,d*d,d*w,w*w,d*w*w) for d in (da,(da+db)/2,db) for w in (wl,(wl+wh)/2,wh)],(da,db,wl,wh)) for tag,poly,_,(da,db,wl,wh) in cells]
    arr=numerical(cells);nrows=arr.shape[1]-6
    m=arr[:,:nrows]
    # The primal maximizes its minimum row slack and normalizes total mass.
    dual=lp(np.zeros(len(m)),m,True)
    if not dual.success:return None
    ids=np.where(-dual.ineqlin.marginals>1e-10)[0]
    combos=[(cell,co) for cell in cells for co in cell[2]]
    rows=[];sites=[]
    for j in ids:
        cell,co=combos[j];rows.append([sum(k*h for k,h in zip(poly,co)) for poly in cell[1][:nrows]])
        sites.append((co,cell[3]))
    w=[F(float(-dual.ineqlin.marginals[j])).limit_denominator(10**12) for j in ids]
    tot=sum(w);w=[v/tot for v in w]
    def slacks(w):return [sum(t*row[k] for t,row in zip(w,rows)) for k in range(nrows)]
    ss=slacks(w)
    if min(ss)<0:
        eq=[[1]*len(w)];rhs=[1]
        for k in sorted(range(nrows),key=lambda k:abs(float(ss[k]))):
            if len(eq)>=len(w):break
            row=[v[k] for v in rows]
            if np.linalg.matrix_rank(np.asarray(eq+[row],float),tol=1e-12)>len(eq):
                eq.append(row);rhs.append(0)
        if len(eq)!=len(w):return None
        w=rational_solve(eq,rhs)
        if w is None or min(w)<0 or min(slacks(w))<0:return None
        ss=slacks(w)
    assert sum(w)==1 and min(ss)>=0 and min(w)>=0
    return dict(model="box_envelope_true_site_positions" if point_controls else "joint_Bernstein_outer_primal",N=N,mass_band=band,neighbour_case=case,atoms=[dict(d=p[1],W=p[2],mass=t,controls=p,cell=c) for (p,c),t in zip(sites,w)],min_slack=min(ss),rows=nrows)

def audit(b,band=None,case=None):
    exact=actual_candidate(b);outer=bern_law(b,6,band,case)
    if outer is None and not band:outer=bern_law(b)
    if exact:exact["physical"]=physical_check(exact)
    point=bern_law(b,6,band,case,True)
    return dict(site_law=exact,box_lp=outer,point_box_lp=point)




