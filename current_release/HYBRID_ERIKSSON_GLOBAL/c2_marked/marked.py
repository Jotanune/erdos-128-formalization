from setup import *
from scipy.optimize import linprog,OptimizeWarning
import warnings
warnings.filterwarnings("ignore",category=OptimizeWarning)
from functools import lru_cache

@lru_cache(None)
def tables():
    with np.load(HERE/"colored8.npz") as f:g=f["gid"];six=f["six"];pair=f["pair"]
    ix=np.repeat(np.arange(len(g)),28)
    sheets=[]
    for event in range(6):
        sel=pair.ravel()==event
        sheets.append(sparse.coo_matrix((np.ones(int(sel.sum()),dtype=np.int16),(ix[sel],six.ravel()[sel])),shape=(len(g),1031)).tocsr())
    whole=sum(sheets).tocsr()
    assert np.all(whole.sum(axis=1).A.ravel()==28)
    starts=np.r_[0,np.flatnonzero(np.diff(g))+1];assert len(starts)==410
    return g,starts,whole,sheets

def bounds(key):
    from solve import domains,clip,g as geom
    from common import T
    b=clip(domains()[key]["box"]);aa,_=geom.box_params(T,F(919,2500),b);(xl,xh),z,(il,ih),(ll,lh)=b
    j=aa["j"];c=(xl*(1-xl)*ll,xh*(1-xh)*lh);u=(max(F(0),il-j.hi),ih-j.lo)
    # Events YY-edge, XY-edge, XX-edge, total ordered-edge density, independent red pair.
    return {"YY":(2*j.lo,2*j.hi),"XY":(2*c[0],2*c[1]),"XX":(2*u[0],2*u[1]),
        "edge":(max(F(151,500),2*(il+c[0])),min(F(3197,10000),2*(ih+c[1]))),"redpair":(xl*xl,xh*xh)}

def vals_and_laws(key):
    data=read(HERE/("pair_"+key+".json"));p=np.array(data["colored6"],dtype=np.int64);q=np.array(data["plain8"],dtype=np.int64)
    g,st,B,s=tables()
    assert p.sum()==28*q.sum() and len(p)==1031 and len(q)==410
    return p,q

def repaired(v,h,p,q,scale):
    g,st,B,s=tables()
    # v and h are integer-valued six-site price and 28 times the eight-site repair addend.
    mn=np.minimum.reduceat(np.asarray(B@v+h).ravel(),st)
    # Any physical extension has E(Bv+h)>=E(min over colorings); E(h)>=0 if sign of h is chosen opposite below.
    return mn,F(int(p.astype(object)@v)-sum(int(w)*int(z) for w,z in zip(q,mn)),28*int(sum(q))*scale)

def support(key):
    p,q=vals_and_laws(key);g,st,B,S=tables();end=np.r_[st[1:],len(g)]
    v=(p==0).astype(np.int64)
    mn,sl=repaired(v,np.zeros(len(g),dtype=np.int64),p,q,1)
    rates={mode:[] for mode in ("none","YY","XY","XX","edge","redpair")}
    caps=bounds(key);mats=dict(YY=S[1],XY=S[3],XX=S[5],edge=S[1]+S[3]+S[5],redpair=S[4]+S[5])
    # Reducing to a fixed function of the type-six event gives an exact anchor.
    # A row (lo*B-M)@v or (M-hi*B)@v has nonpositive physical expectation when v>=0.
    # Adding it to Bf can safely increase an attained pointwise lower envelope.
    best=(sl,dict(vector=v.tolist(),family="support",which="none",scale=1))
    for k,W in mats.items():
        for side in range(2):
            c=caps[k][side]
            for tag,sel in [("zero",v),("positive",(p>0).astype(np.int64))]:
                h=c.numerator*(B@sel).astype(object)-c.denominator*(W@sel).astype(object)
                if side:h=-h
                unit=np.zeros(1031,dtype=np.int64)
                mn,slack=repaired(unit,h,p,q,c.denominator);rates[k].append(dict(side=side,pattern=tag,slack=slack))
                if slack<best[0]:best=(slack,dict(vector=unit.tolist(),family=k,which=side,anchor=tag,scale=c.denominator))
    save("support_"+key+".json",dict(fixed_p=len(np.flatnonzero(p)),fixed_q=len(np.flatnonzero(q)),support=sl,remaining_types=int(np.sum((B@v)==0)),best=best[0],row=best[1],screen=rates))
    print(key,"sparse support",float(sl),"best",float(best[0]),flush=True)
def price(key,maxiter=20):
    p,q=vals_and_laws(key);g,st,B,S=tables();end=np.r_[st[1:],len(g)];use=np.flatnonzero(q);P=p/p.sum();Q=q[use]/q.sum()
    # With both data fixed, only eight-types of positive mass enter the discovery LP.
    # The final integer envelope still checks all 49,849 types.
    block=sparse.csr_matrix((np.ones(len(g)),(np.arange(len(g)),g)),shape=(len(g),410))[:,use]
    v0=(p==0).astype(np.int64);hv=B@v0
    cand=set(st[use]);cand.update(int(st[j]+np.argmin(hv[st[j]:end[j]])) for j in use)
    trace=[];best=F(0);witness=None;start=time.monotonic()
    for i in range(maxiter):
        a=np.array(sorted(cand));m=sparse.hstack((-B[a]/28,block[a]),format="csr")
        rr=linprog(np.r_[P,-Q],A_ub=m,b_ub=np.zeros(len(a)),bounds=[(-1.,1.)]*1031+[(-1.,1.)]*len(use),method="highs",options={"threads":1,"time_limit":18})
        if not rr.success:trace.append(dict(status=rr.message));break
        v=rr.x[:1031];grid=10**5;z=np.rint(v*grid).astype(np.int64);mn,score=repaired(z,0,p,q,grid)
        trace.append(dict(columns=len(a),rational_score=score,master=rr.fun))
        if score<best:
            best=score;witness=dict(six=z.tolist(),scale=grid,min28=mn.tolist(),score=score)
        if best< F(-1,5000) or (best<0 and i>=5):break
        values=B@v/28;fresh=set()
        for j,jj in enumerate(use):
            sub=values[st[jj]:end[jj]];idx=int(np.argmin(sub))
            if sub[idx]<rr.x[1031+j]-1e-8:
                fresh.add(st[jj]+idx)
                top=np.argsort(sub)[:3];fresh.update(int(st[jj]+k) for k in top)
        fresh.difference_update(cand)
        if not fresh:break
        cand.update(fresh)
    save("price_"+key+".json",dict(key=key,witness=witness,trace=trace,seconds=time.monotonic()-start,source_sha=sha(HERE/("pair_"+key+".json"))))
    print(key,"offer",float(best),len(trace),flush=True)
if __name__=="__main__":
    for key in sys.argv[1].split(","):support(key);price(key)

