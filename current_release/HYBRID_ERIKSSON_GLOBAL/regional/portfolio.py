from solve import domains,clip,engine,layers
from catalog import *
import round3_dual as dual
from scipy.optimize import linprog
import warnings
sys.path.insert(0,str(HERE.parent/"audit"))
from upt import strengthened_theta

@lru_cache(None)
def hparams():
    cap=F(3197,10000);M=F(919,2500);s=(F(1,2)-M)/(1-M);K=s*(1-s)/(M*M)
    out={}
    for de,ka,la in [(F(0),F(1,8),F(1,4)),(F(1,2),F(0),F(1,10)),(F(0),F(1,2),F(1,10)),(F(0),F(0),F(1,4))]:
        weight=F(1,2)-de;t=strengthened_theta(T,de,ka,la,cap)
        A=t*la/2;B=1-t;C=t/(2*la)
        co=[-2*T-4*T*A,-4*T*B,-2*T-4*T*C,1-weight,weight,ka,-ka+C/2,-de+B/2,A/2]
        out[f"UPT_reserve_{de}_{ka}_{la}"]={f"u{j}":c for j,c in enumerate(co) if c}
    for k in (F(0),s*s/(4*K),s*s/(2*K)):
        out[f"residual_{k}"]={"block0":-4*T+4*K*k*k,"block1":F(1,2),"block2":-1,"block3":-8*K*k}
    return out

@lru_cache(None)
def allprim():
    d=dict(primitives());s=np.load(HERE.parent/"structural"/"order6_colored.npy")
    for j in range(4):d["block"+str(j)]=(sparse.csr_matrix(s[:,j,:]),720)
    return d

def open_rows(b,full=False):
    pr=allprim();cs=catalog(clip(b),"E");cs.update(hparams())
    base={k:v for k,v in cs.items()}
    for tag,terms in base.items():
        mat=sum(float(v)/pr[k][1]*pr[k][0] for k,v in terms.items());mat=mat.tocsr()
        for i in range(mat.shape[0]):
            v=mat.getrow(i).toarray().ravel()
            if v.min()<-1e-14 and v.max()>0:yield (tag,i),v
    raw,aux=dual.data();eqs=dual.recipes(raw,aux,b,"any",True,True)[0]
    for nm in ("main","aux"):
        for k,(A,d) in aux[nm=="aux"].items():pr[nm+k]=(sparse.csr_matrix(A),d)
    pr={**raw,**pr}
    for i,(tag,e) in enumerate(eqs):
        native=[(k,v) for k,v in e.coef.items() if k!="1"]
        if not native:continue
        mat=sum(float(v)/pr[k][1]*pr[k][0] for k,v in native)
        if not full and mat.shape[0]>35:continue
        for j in range(mat.shape[0]):
            a=mat.getrow(j).toarray().ravel()+float(e.coef.get("1",0)); 
            if a.min()<-1e-14 and a.max()>0:yield ("r3",i,j),a

def round_archive(key,b,p):
    record={}
    def capture(name,value):
        if "ldl" in value:record.update(value)
    save_old=dual.save;dual.save=capture
    try:dual.propose(key,"any","cuts",b,p)
    finally:dual.save=save_old
    assert record["branch"]=="any";return record

def candidates(key,cs,b):
    for p in sorted(ARCH.glob("round3_cert_*_any.json")):
        yield ("archive",p.name),dict(read(p),box_override=b)
    o=str(cs.get("origin",key)).replace("origin","")
    members=cs.get("members",[])
    chosen={"patch_"+o}
    if members:chosen.add("tile_"+members[0].split("/")[0])
    for name in sorted(chosen):
        p=ARCH/("round3_cuts_"+name+"_any.npz")
        if p.exists():yield ("ray",p.name),round_archive(key,b,p)

def cert_column(label,b,co):
    p=allprim()
    if label[0]=="r3":
        raw,aux=dual.data()
        for j,lib in enumerate(aux):
            raw.update({("aux" if j else "main")+k:(sparse.csr_matrix(a),d) for k,(a,d) in lib.items()})
        e=dual.recipes(raw,aux,b,"any",True,True)[0][label[1]][1].coef;i=label[2];p=raw
    else:e=co[label[0]];i=label[1]
    result=np.full(1031,F(e.get("1",0)),dtype=object)
    for k,q in e.items():
        if k=="1":continue
        a,d=p[k];a=a.getrow(i).tocoo()
        result[a.col]+=[q*F(int(v),d) for v in a.data]
    return result

def work(key):
    cs=domains()[key];b=cs["box"];rows=[];lab=[];arch={}
    for l,a in candidates(key,cs,b):
        rr=dual.verify(a,True);arch[l]=rr
        rows.append(np.array(rr,dtype=float)*1e-14);lab.append(l)
    for l,a in open_rows(b):rows.append(a);lab.append(l)

    mat=np.stack(rows);norm=abs(mat).max(axis=1);R=mat/norm[:,None]
    # Restricted master on type columns, priced over all 1031 after each solve.
    cand=np.argsort(np.mean(R[:len(arch)],axis=0))[-65:]
    sols=[];start=time.monotonic();z=None
    for it in range(24):
        A=sparse.hstack([sparse.csr_matrix(R[:,cand].T),-np.ones((len(cand),1))],format="csr")
        rr=linprog(np.r_[np.zeros(len(R)),1.],A_ub=A,b_ub=np.zeros(len(cand)),A_eq=np.r_[np.ones(len(R)),0][None,:],b_eq=[1.],bounds=[(0,None)]*len(R)+[(None,None)],method="highs-ds",options={"time_limit":20,"threads":1})
        if not rr.success:sols.append(dict(status=rr.message));break
        z=np.maximum(rr.x[:-1],0);upper=z@R;worst=upper.max();lb=rr.fun
        sols.append(dict(lower=lb,upper=worst,size=len(cand),it=it))
        if worst<-1e-10 or lb>1e-9 or worst<=lb+1e-9:break
        new=np.setdiff1d(np.argsort(upper)[-45:],cand)
        if len(new)==0:break
        cand=np.r_[cand,new]
    out=dict(key=key,runs=sols,rows=len(R),seconds=time.monotonic()-start,box=b)
    if z is not None and max(z@R)<-1e-10:
        co=catalog(clip(b),"E");co.update(hparams());upper=np.zeros(1031,dtype=object);records=[]
        for i in np.flatnonzero(z>1e-13):
            w=F(round(z[i]/norm[i]*10**13),10**13);l=lab[i];records.append((l,w))
            if l in arch:v=np.array([F(int(q),10**14) for q in arch[l]],dtype=object)
            else:v=cert_column(l,b,co)
            upper+=w*v
        out.update(exact=max(upper),weights=records)
    save("portfolio_"+key+".json",out);print(key,out.get("exact"),sols[-1],len(R),flush=True)

if __name__=="__main__":
    warnings.filterwarnings("ignore",message="Unrecognized options.*")
    for key in sys.argv[1].split(","):work(key)
