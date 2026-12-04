from exchange import *
# Historical modules set thread env at import. Pin their writes and restore the instance on exit.
def pin(old):
    def setter(self,key,value):
        if str(key) in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","NUMEXPR_NUM_THREADS"):value="1"
        return old(self,key,value)
    return setter
os._Environ.__setitem__=pin(os._Environ.__setitem__)
sys.path.insert(0,str(REG))
os.chdir(ARCH)
from joint import columns6
from portfolio import dual,domains,clip,catalog,hparams,cert_column
os.chdir(D)
from matrix import rows,keyvec
from scipy.optimize import linprog
from scipy import sparse
import warnings
warnings.filterwarnings("ignore",message="Unrecognized options.*")

def solve(k):
    start=time.monotonic();front=read(REG/"frontier.json");o=k.split(".")[0] if "/" in k else None
    if o:
        b=[tuple(map(F,a)) for a in front[o][k]];cs=dict(box=b,origin=o,members=[k])
    else:cs=domains()[k];b=cs["box"]
    names,old,bank=columns6(k,cs,b)
    # Include the exact tile candidate at distant leaves as well (R3.4 any).
    neigh=[] if not o else ["round3_cuts_patch_"+o+"_any.json","round3_cuts_tile_"+k.split("/")[0]+"_any.json"]
    for n in neigh:
        path=REG/"retarget_sources"/n
        if not path.exists():continue
        tag=("retarget",n);cert=dict(read(path),box_override=b)
        v=dual.verify(cert,True);bank[tag]=v
        names.append(tag);old=np.vstack((old,np.asarray(v,dtype=float)*1e-14))
    policies=list(rows(b));rows0=[l for l,v in policies];P=np.stack([v for l,v in policies])
    tags=names+[("exchange",l) for l in rows0]
    A=np.vstack((old,P));norm=np.maximum(A.max(axis=1),1e-16);R=np.maximum(A/norm[:,None],-300)
    # Fixed positive weights summing one ensure that the dual is a valid convex combination.
    # Initial rows include all historical templates, then choose robustly by current reduced cost.
    use=set(i for i,t in enumerate(tags) if t in bank)
    use.update(len(names)+j for j,(l,z) in enumerate(policies) if l[0]==3 and l[1]==6 and l[2]==5 and l[3]=="0")
    trace=[];co=catalog(clip(b),"E");co.update(hparams());cache=None;prim=None
    for it in range(72):
        ids=np.array(sorted(use),dtype=int);a=R[ids]
        model=sparse.csr_matrix(np.column_stack([a.T,-np.ones(1031)]))
        res=linprog(np.r_[np.zeros(len(ids)),1],A_ub=model,b_ub=np.zeros(1031),A_eq=np.r_[np.ones(len(ids)),0][None,:],b_eq=[1.],
                 bounds=[(0,None)]*len(ids)+[(None,None)],method="highs-ds",options={"time_limit":12,"threads":1,"primal_feasibility_tolerance":1e-9,"dual_feasibility_tolerance":1e-9})
        if not res.success:trace.append(dict(status=res.message));break
        z=np.maximum(0,res.x[:-1]);p=np.maximum(0,-res.ineqlin.marginals);p/=sum(p)
        ub=float(np.max(z@a));scores=R@p
        trace.append(dict(step=it,upper=ub,minimum=float(min(scores)),rows=len(use)))
        if ub< -2e-10:
            upper=np.zeros(1031,dtype=object);items=[]
            if cache is None:cache=decks()
            for j in np.flatnonzero(z>0):
                ii=ids[j];tag=tags[ii];v=F(str(z[j]/norm[ii])).limit_denominator(10**20)
                if tag in bank:col=np.array([F(int(q),10**14) for q in bank[tag]],dtype=object)
                elif tag[0]=="exchange":col=keyvec(tag[1],*cache)
                else:col=cert_column(tag,b,co)
                upper+=v*col;items.append((tag,str(v)))
            if max(upper)<0:
                obj=dict(key=k,box=b,exact_max=max(upper),weights=items,seconds=time.monotonic()-start)
                (D/("cert_"+fname(k)+".json")).write_text(json.dumps(obj,default=str),encoding="utf-8")
                print("CLOSED",k,max(upper),flush=True);break
        new=[u for u in np.argsort(scores) if u not in use and scores[u]<ub-5e-9][:55]
        if not new:break
        use.update(new)
    np.save(D/("master_"+fname(k)+"_phi.npy"),p)
    obj=dict(key=k,trace=trace,seconds=time.monotonic()-start,source_rows=len(names),exchange_rows=len(P))
    (D/("master_"+fname(k)+".json")).write_text(json.dumps(obj),encoding="utf-8")
    print(k,trace[-1],obj["seconds"],flush=True)
def fname(s):return s.replace("/","_").replace(".","p")
if __name__=="__main__":
    for key in sys.argv[1:]:solve(key)


