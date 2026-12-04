"""Generate and carry rational SOS directions across the five remaining density intervals."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from c4_portfolio import *
from collections import defaultdict
from scipy import sparse
import warnings
warnings.filterwarnings("ignore",message=".*options")
def solve_window(b,l,h,tag,archive,initial_extra=None,separate_extra=None,gram_oracle=None,hard_gram=False,max_rounds=10,initial_base=None):
    base=slabs.catalog(b,h) if initial_base is None else dict(initial_base)
    for key in extra_names() if initial_base is None else ():
        try:_,a,d=regenerate(key,b,l,h)
        except ValueError:continue
        base[(key,)]=(a[:,None],(F(1),),d)
    if initial_extra is not None:
        for k,a,d in initial_extra():base[(k,)]=(a[:,None],(F(1),),d)
    GR,loc,ps,refs,K,bridge=slabs.repo()
    cache={}
    def table(key,co):
        key0=(key,tuple(co))
        if key0 in cache:return cache[key0]
        if key.startswith("gram_"):
            _,t,i=key.split("_");A=GR[int(t),int(i)];M=A
        elif key in ("nebase","edgebase","edgesh","e2sos"):
            A=np.asarray(ps[key]);M=A@np.array(co,dtype=float)
        else:
            assert len(co)==7;A=K;M=K@np.array(co,dtype=float)
        cache[key0]=A,M;return A,M
    def add(key,co,vec):
        A,M=table(key,co);v=np.asarray(vec,dtype=np.int64);assert max(abs(v))<=100000
        q=(v[:,None]*v[None,:]).ravel()
        if sparse.issparse(A):
            tag=(key,"S",tuple(vec),tuple(co))
            if tag not in base:base[tag]=((A@q)[:,None],(F(1),),40320)
        elif A is K:
            tag=(key,",".join(map(str,vec)))
            if tag not in base:base[tag]=(np.stack([A[:,:,j]@q for j in range(len(co))],axis=1),tuple(co),40320)
        else:
            tag=(key,"S",tuple(vec),tuple(co))
            if tag not in base:base[tag]=(np.stack([A[:,:,j]@q for j in range(len(co))],axis=1),tuple(co),40320)
    # Only use a physical coefficient recipe already generated for this very interval.
    for ix,ar in list(base.items()):
        if len(ix)==4 and ix[1]=="S":table(ix[0],ix[3])
        if len(ix)==2 and ix[0] in (*slabs.edge.coeffs(),"cut_R","variance_edge"):table(ix[0],ar[1])
    slopes={key:co for key,co in cache if not key.startswith(("gram_","e2","edge","nebase"))}
    for key,cs,v in archive:
        co=tuple(map(F,cs))
        if (key,co) in cache:add(key,co,v)
        elif key in slopes:add(key,slopes[key],v)
    hist=[]
    for it in range(max_rounds):
        rec={};record={};store0=slabs.store;solver0=slabs.linprog
        def spy(*a,**kw):
            kw["options"]=dict(kw["options"],time_limit=60)
            ans=solver0(*a,**kw)
            if ans.success:record["primal"]=ans.x[:410].copy()
            return ans
        slabs.store=lambda n,r:rec.update(r);slabs.linprog=spy
        try:slabs.solve(b,l,h,base,hard_gram=hard_gram)
        finally:slabs.store=store0;slabs.linprog=solver0
        hist.append(dict(round=it,ceiling=rec.get("best"),rows=len(base)))
        put(ROOT/(tag+"_trace.json"),hist)
        if "exact" in rec:
            put(ROOT/(tag+".json"),rec);return rec,archive
        if not record:break
        p=record["primal"];cand=[]
        for (key,co),(_,M) in cache.items():
            n=math.isqrt(M.shape[1]);mom=np.asarray(p@M).reshape(n,n)/40320
            val,V=np.linalg.eigh((mom+mom.T)/2)
            for lam,vec in zip(val[:6],V.T[:6]):
                if lam>=-1e-12:break
                z=np.rint(vec*100000).astype(np.int64)
                if z[np.flatnonzero(z)[0]]<0:z=-z
                cand.append((float(lam),key,co,z.tolist()))
        for _,k,co,v in sorted(cand,key=lambda q:q[0])[:100]:
            add(k,co,v);archive.append([k,list(co),v])
        if gram_oracle is not None and it in (0,2,5):
            for key,cs,v in gram_oracle(p,base):
                assert key.startswith("gram_") and list(map(F,cs))==[F(1)]
                add(key,(F(1),),v);archive.append([key,cs,v])
        for _,nm,v in cm.price_local(p,l,h,24):
            k,arr,d=cm.localrow(nm,v,l,h);base[(k,)]=(arr[:,None],(F(1),),d)
        if separate_extra is not None:
            for k,arr,d in separate_extra(p,it):base[(k,)]=(arr[:,None],(F(1),),d)
        if it%2==0:
            for k,arr,d in fc.pricing(p,b,l,h,12):base[(k,)]=(arr[:,None],(F(1),),d)
        np.savez_compressed(ROOT/(tag+"_primal.npz"),primal=p)
        put(ROOT/(tag+"_directions.json"),archive)
    return rec,archive
def campaign():
    old=read(ROOT/"p240_partition.json");assert not old["left"]
    slabs.oldfetch_c4=slabs.fetch;slabs.fetch=imported
    b=F(3,125);archive=[];accepted=old["accepted"][:];open_now=sorted(old["open"],key=lambda w:w[3]);tag="c5window240"
    for i,(_,a,z,v) in enumerate(open_now):
        l,h=F(a),F(z);n=tag+"_"+str(l).replace("/","d")+"_"+str(h).replace("/","d")
        if (ROOT/(n+".json")).is_file():r=read(ROOT/(n+".json"))
        else:r,archive=solve_window(b,l,h,n,archive)
        if "exact" in r:accepted.append([n,str(l),str(h),str(r["exact"])])
        holes=[k for k in old["open"] if not any(k[1:3]==j[1:3] for j in accepted)]
        put(ROOT/(tag+"_partition.json"),dict(b=b,accepted=accepted,open=holes,left=[]))
if __name__=="__main__":campaign()
