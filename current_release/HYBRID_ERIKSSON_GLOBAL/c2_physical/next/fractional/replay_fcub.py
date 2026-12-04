"""Independent exact FCUB replay. No producer primitive/table used. CLI replay_fcub.py cert.json b lo hi."""
from audit_fraction import *
from fractions import Fraction as Q
import argparse,math,gzip,pickle
def coefficients(tag,b,lo,hi):
    prefix,h,ell,a,k,j,dt,vs=tag.split("_");assert prefix=="FCUB";h,a,k,d=map(int,(h,a,k,dt));ell,j=Q(ell),Q(j);v=tuple(map(int,vs.split(".")))
    assert ell>0 and abs(j)<=Q(1,3) and abs(a)<=1 and abs(a)+abs(1+k)<=2 and math.gcd(d,*v)==1 and 1<=d<=1000 and max(map(abs,v))<=d
    l,u=lo/2,hi/2;assert 0<=4*b<=l<u<=Q(1,4)
    c=(u-4*b)/(2*ell)-k*u;J=j*min(c+k*l,c+k*u);assert min(c+k*l,c+k*u)>0
    def endpoint(p):
        g=c+k*p
        Dv=Q(round((-J*((p-4*b)/(2*g))**2)*10**9),10**9)
        def signed(z):
            coeff=(p-4*b-z*Dv,-g,-z*J)
            def val(t):return t*(coeff[0]+t*(coeff[1]+t*coeff[2]))
            def slope(t):return coeff[0]+t*(2*coeff[1]+3*t*coeff[2])
            if slope(0)<=0:return Q(0)
            if slope(1)>=0:return val(1)
            lower,upper=Q(0),Q(1)
            for _ in range(19):
                t=(lower+upper)/2
                if slope(t)<=0:upper=t
                else:lower=t
            t=(lower+upper)/2;mult=slope(t);endpoint=upper if mult>=0 else lower
            return Q(math.ceil(10**12*(val(t)+mult*(endpoint-t))),10**12)
        return max(signed(1),signed(-1)),Dv
    Al,Dl=endpoint(l);Au,Du=endpoint(u)
    Am=(Au-Al)/(u-l);Dm=(Du-Dl)/(u-l)
    co=list(map(Q,[Al-l*Am-2*b,Am,1,c-2*b,a,Dm-a,k,0,Dl-l*Dm,J]))
    return h,v,d,co
def fresh(tag,b,lo,hi,G):
    # Independent producer: every tail ordering on rooted isomorphic embeddings, plus independent Bernstein bounds.
    sys.path.insert(0,str(D.parent))
    from audit_cubic import cellproof
    from audit_best_cubic import direct
    h,v,d,cs=coefficients(tag,b,lo,hi)
    assert h>=0 and h<len(G[5][1])
    ref=G[5][1][h];assert len(v)==len(masklist(ref))
    c,u,one,c2,a,dsp,k,zero,ds,c3=cs;assert one==1 and zero==0
    gates=[cellproof((c+2*b+u*P,sign*(ds+(dsp+a)*P)-(P-4*b),c2+2*b+k*P,sign*c3)) for P in (lo/2,hi/2) for sign in (-1,1)]
    Hs=[direct(g,ref,v,d,cs) for g in G[8][1]]
    den=4*math.factorial(8)*d**3*math.lcm(*(x.denominator for x in cs))
    arr=[int(x*den) for x in Hs];assert all(x==Q(n,den) for x,n in zip(Hs,arr))
    return arr,den,gates
def run(path,b,lo,hi,limit=None):
    start=time.monotonic();G=gen_tf_graphs_up_to(8);raw=json.loads(path.read_bytes());pub=isinstance(raw,list)
    if pub:
        rs=[x for x in raw if x["family"].startswith("FCUB_")];tags=[r["family"] for r in rs]
        catalog=path.parent/path.name.replace("_dual.json","_catalog.pkl.gz")
        if tags:
            with gzip.open(catalog,"rb") as f:original=pickle.load(f)[2]
    else:rs=[];tags=[x["label"] for x in raw["examples"]]
    if limit is not None:assert not pub;tags=tags[:limit]
    from fractional_cubic_api import row
    examples={}
    for ix,tag in enumerate(tags):
        v,d,bern=fresh(tag,b,lo,hi,G)
        if pub:
            r=rs[ix];assert r["kind"]=="L" and r["index"]==0 and list(map(F,r["coeff"]))==[1] and F(r["weight"])>=0 and r["den"]==d
            ov,od=original[tag]
        else:_,ov,od=row(tag,b,lo,hi)
        assert d==od and v==list(map(int,ov))
        examples[tag]={"den":str(d),"sha256_integer_vector":hashlib.sha256("\n".join(map(str,v)).encode()).hexdigest(),"Bernstein_domains":bern}
    rep=dict(certificate=path.name,input_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),threshold=str(b),rho=[str(lo),str(hi)],complete_active=pub,checked_labels=len(tags),compared=len(tags)*410,max_abs_difference="0" if tags else None,rows=examples,seconds=time.monotonic()-start)
    (D/(path.stem+"_FCUB_replay.json")).write_text(json.dumps(rep,indent=2),encoding="utf-8")
    print(path.name,len(tags),rep["compared"],rep["seconds"])
if __name__=="__main__":
    path=Path(sys.argv[1]);run(path,F(sys.argv[2]),F(sys.argv[3]),F(sys.argv[4]),int(sys.argv[5]) if len(sys.argv)>5 else None)

