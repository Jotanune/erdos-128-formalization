from portfolio import *
from fractions import Fraction as F
import scipy.sparse as sp
AUD=HERE.parent/"audit";GLOB=HERE.parent/"global"

@lru_cache(None)
def tables8():
    t=read(AUD/"bridge_tables.json");cnt=np.array(t["counts"]);edges=np.array(t["edges"])
    with gzip.open(GLOB/"components_cap_target.pkl.gz","rb") as f:raw=pickle.load(f)
    return np.array(t["color_to_plain"]),cnt,edges,raw

def density(b):
    (xl,xh),z,(il,ih),(ll,lh)=clip(b)
    return max(2*(il+xl*(1-xl)*ll),F(151,500)),min(2*(ih+xh*(1-xh)*lh),F(3197,10000))

def r8(b):
    owner,cnt,e,raw=tables8();lo,hi=density(b)
    for k in range(38):
        yield ("lo",k),np.array([F(int(n),28)-lo*int(q)/28 for n,q in zip(e[:,k],cnt[:,k])],dtype=object)
        yield ("hi",k),np.array([hi*int(q)/28-F(int(n),28) for n,q in zip(e[:,k],cnt[:,k])],dtype=object)
    for key,v in raw.items():yield ("SOS_component",key),np.array(v,dtype=object)
    for nm in ["E_489_20000_exact_columns.json","B_489_20000_exact_columns.json"]:
        if (GLOB/nm).exists():
            doc=read(GLOB/nm);field=next(k for k in ("columns","values","vector","per_type","coefficients") if k in doc)
            yield ("SOS_full",nm),np.array(list(map(F,doc[field])),dtype=object)

    # Exact singleton projections from the density-disintegration and family contributions are sufficient to run this master.

def columns6(key,cs,b):
    labs=[];rows=[];bank={}
    for tag,a in candidates(key,cs,b):
        rr=dual.verify(a,True);bank[tag]=rr;labs.append(tag);rows.append(np.array(rr,dtype=float)*1e-14)
    for l,row in open_rows(b,True):rows.append(row);labs.append(l)
    return labs,np.stack(rows),bank

def solve_joint(key,steps=25):
    start=time.monotonic();cs=domains()[key];b=cs["box"];l6,A,bank=columns6(key,cs,b)
    ow,cnt,e,raw=tables8();U=sp.coo_matrix((np.ones(1031),(np.arange(1031),ow)),shape=(1031,38)).tocsr()
    B=sp.csr_matrix(cnt/28);glob=dict(r8(b));l8=list(glob);Z=np.stack([np.asarray(x,dtype=float) for x in glob.values()])
    nm6=np.maximum(np.max(A,axis=1),1e-18);nm8=np.maximum(np.max(Z,axis=1),1e-18)
    Q=np.maximum(A/nm6[:,None],-300);S=np.maximum(Z/nm8[:,None],-300)
    # Exact repair uses untruncated tails, which can only lower an upper bound.
    rows6=list(range(len(bank)));rows8=list(range(len(l8)));trace=[];co=catalog(clip(b),"E");co.update(hparams())
    for it in range(steps):
        a,b8=len(rows6),len(rows8)
        m1=sp.hstack([sp.csr_matrix(Q[rows6].T),sp.csr_matrix((1031,b8)),-U,-np.ones((1031,1)),sp.csr_matrix((1031,1))])
        m2=sp.hstack([sp.csr_matrix((410,a)),sp.csr_matrix(S[rows8].T),B,sp.csr_matrix((410,1)),-np.ones((410,1))])
        n=a+b8+40;objective=np.r_[np.zeros(n-2),1,1];eq=np.r_[np.ones(a+b8),np.zeros(40)][None,:]
        s=linprog(objective,A_ub=sp.vstack([m1,m2],format="csr"),b_ub=np.zeros(1441),A_eq=eq,b_eq=[1.],bounds=[(0,None)]*(a+b8)+[(0,0)]+[(None,None)]*39,method="highs-ds",options={"time_limit":28,"threads":1,"primal_feasibility_tolerance":1e-9,"dual_feasibility_tolerance":1e-9})
        if not s.success:trace.append(dict(status=s.message));break
        u=np.maximum(0,s.x[:a]);v=np.maximum(0,s.x[a:a+b8]);g=s.x[a+b8:-2]
        ub=max(u@Q[rows6]-U@g)+max(v@S[rows8]+B@g);p=np.maximum(0,-s.ineqlin.marginals[:1031]);q=np.maximum(0,-s.ineqlin.marginals[1031:])
        sc=Q@p;trace.append(dict(it=it,upper=ub,six=a,eight=b8,least=float(min(sc))))
        if ub< -1e-11:
            w6=[];w8=[];V6=np.zeros(1031,dtype=object);V8=np.zeros(410,dtype=object);h=np.array([F(round(x*10**13),10**13) for x in g],dtype=object)
            for i,j in enumerate(rows6):
                w=F(round(u[i]/nm6[j]*10**15),10**15)
                if not w:continue
                tag=l6[j];w6.append([tag,w]);arr=np.array([F(int(x),10**14) for x in bank[tag]],dtype=object) if tag in bank else cert_column(tag,b,co);V6+=w*arr
            for i,j in enumerate(rows8):
                w=F(round(v[i]/nm8[j]*10**15),10**15)
                if not w:continue
                tag=l8[j];w8.append([tag,w]);V8+=w*glob[tag]
            ex=max(V6-h[ow])+max(V8+cnt.astype(object)@h/28)
            if ex<0:
                save("cert_joint_"+key+".json",dict(key=key,box=b,target=T,upper=ex,weights6=w6,weights8=w8,h=h.tolist(),members=cs.get("members",[])));break
        new=[i for i in np.argsort(sc) if i not in set(rows6) and sc[i]<s.fun-1e-8][:25]
        if not new:break
        rows6+=new
    out=dict(key=key,density=density(b),trace=trace,seconds=time.monotonic()-start);save("joint_"+key+".json",out);print("joint",key,trace[-1],time.monotonic()-start,flush=True)
if __name__=="__main__":
    warnings.filterwarnings("ignore",message="Unrecognized options.*")
    for key in sys.argv[1].split(","):solve_joint(key)

