from common2 import *
from localcuts import table
def inspect_cuts(p,hi,seed,nstart=24):
    start=time.monotonic();raw=table();gr=loadp("gram.pkl.gz");risk=hi/2-4*T;assert risk>0;rng=np.random.default_rng(seed);result={}
    for h,E in enumerate(raw):
        G=gr[6,h];n=math.isqrt(E.shape[1]);M=(p@E).reshape(n,n);K=(p@G).reshape(n,n);M=(M+M.T)/2;K=(K+K.T)/2
        q=float(K.sum());ed=float(M.sum())
        if q<=1e-14:continue
        for ell in (F(1,16),F(1,8),F(1,5),F(1,4),F(1,3),F(1,2),F(3,4)):
            hc=risk/(2*ell)-2*T;ww=M/4+float(hc)*K;ww=(ww+ww.T)/2;np.fill_diagonal(ww,0)
            for _ in range(nstart):
                v=rng.choice([-1,1],n);local=ww@v
                for z in range(n*8):
                    pick=np.argmax(v*local)
                    if v[pick]*local[pick]<=1e-13:break
                    local-=2*v[pick]*ww[pick];v[pick]*=-1
                if v[0]<0:v=-v
                sig="".join("+" if x==1 else "-" for x in v)
                sl=(ed/4+(v@M@v)/4+float(risk*ell/2-2*T)*q+float(hc)*(v@K@v))/40320
                key=(h,str(ell),sig)
                if key not in result:result[key]=sl
    return sorted([(v,k) for k,v in result.items()])
def cut_vectors(rows,hi,totE=None):
    raw=table() if totE is None else totE;gr=loadp("gram.pkl.gz");risk=hi/2-4*T
    for _,(h,le,si) in rows:
        v=np.array([1 if z=="+" else -1 for z in si]);s=(v[:,None]*v[None,:]).ravel();G=gr[6,h];E=raw[h];ell=F(le)
        c=[F(1,4),F(1,4),risk*ell/2-2*T,risk/(2*ell)-2*T];d=math.lcm(*(z.denominator for z in c));ar=(E.sum(axis=1),E@s,np.asarray(G.sum(axis=1)).ravel(),G@s)
        yield "HC_"+str(h)+"_"+le+"_"+si,sum(int(z*d)*x for z,x in zip(c,ar)),40320*d
def prep():
    hi=F(3197,10000);pool={};out={}
    for i,(tag,p) in enumerate(primals()):
        rows=inspect_cuts(p,hi,i,10);hit=[q for q in rows if q[0]<-1e-9][:260];out[tag]=dict(negative=len([z for z in rows if z[0]<-1e-9]),sample=rows[:3])
        for z in hit:pool[z[1]]=min(pool.get(z[1],1.),z[0])
        print(tag,out[tag],flush=True)
    localout("halfpilot.json",out);localout("halfbank.json",sorted((v,k) for k,v in pool.items()))
if __name__=="__main__":prep()
