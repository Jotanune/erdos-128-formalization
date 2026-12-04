from catalog import *
from solve import domains
from round3_dual import data,recipes,feats,load,verify,decode,targets,clip,g
from round3_xy_sdp import system
from scipy.optimize import linprog,OptimizeWarning
import warnings
warnings.filterwarnings("ignore",category=OptimizeWarning,message="Unrecognized options.*")

def gramrow(block,Q):
    n,den,tab=block;ii,jj=np.triu_indices(n)
    v=Q[ii,jj]*np.where(ii==jj,1,2)
    return np.asarray(v@tab).ravel()/den
def make_rows(b,mode,grammar):
    raw,aux=data();f=feats();d=load()
    d.update({k:raw[k][0]/raw[k][1] for k in raw if k.startswith("geo_")})
    r,_=system(d,f,b,True,"any",True)
    eq,_=recipes(raw,aux,b,"any",True,True)
    extras=primitives();raw.update(extras)
    for k,co in catalog(clip(b),mode).items():
        rr=sum(float(q)/extras[key][1]*extras[key][0] for key,q in co.items())
        r.append((k,rr));eq.append((k,Expr(co)))
    for kind,tab in zip(("main","aux"),aux):raw.update({kind+k:(sparse.csr_matrix(a),den) for k,(a,den) in tab.items()})
    rows=[];labels=[]
    for i,((name,v),(nm,e)) in enumerate(zip(r,eq)):
        assert nm==name
        v=sparse.csr_matrix(v);v.eliminate_zeros();ids=np.flatnonzero(np.diff(v.indptr)>0)
        rows.append(v[ids]);labels.extend([("linear",i,int(j)) for j in ids])
    if grammar is not None:
        rows.append(sparse.csr_matrix(grammar["rows"]));labels.extend([("bank",j) for j in range(len(grammar["rows"]))])
    return sparse.vstack(rows,format="csr"),labels,eq,raw

def make_bank():
    raw,aux=data();bank=[];labels=[];dedup=set()
    files=list(sorted(ARCH.glob("round3_cert_*.json")))
    for path in files:
        doc=read(path)
        for k,(L,block) in enumerate(zip(doc["ldl"],raw["PSD"])):
            n=block[0];ll=np.zeros((n,n))
            for i,rr in enumerate(L):ll[i,:i+1]=rr
            ll/=np.max(abs(ll));r=gramrow(block,ll@ll.T);norm=max(abs(r))
            if not norm or min(r)>=0:continue
            r/=norm;h=r.round(6).tobytes()
            if h in dedup:continue
            dedup.add(h);bank.append(r);labels.append((path.name,k))
    with gzip.open(HERE/"gram_bank.pkl.gz","wb") as file:pickle.dump(dict(rows=np.stack(bank),labels=labels),file)
    print("bank",len(bank))
def split_negative(pv,raw):
    out=[]
    for k,(n,den,tab) in enumerate(raw["PSD"]):
        ii,jj=np.triu_indices(n);a=np.zeros((n,n));a[ii,jj]=tab@pv/den;a[jj,ii]=a[ii,jj]
        vals,V=np.linalg.eigh(a)
        for j in np.flatnonzero(vals<-2e-10)[:6]:
            vec=np.rint(V[:,j]*10**5).astype(np.int64)
            if np.any(vec):
                row=gramrow(raw["PSD"][k],np.outer(vec,vec));row/=np.max(abs(row))
                out.append((("eigen",k,vec.tolist()),row))
    return out

def exact_sum(key,b,mode,labels,weights,eq,raw,bank,den=10**14):
    # All normalizations of physical rows are positive. Round multipliers
    # and enclose the final coefficient from above using integer arithmetic.
    grid=10**20;total=np.zeros(1031,dtype=object);records=[];gram=defaultdict(list);factored=defaultdict(lambda:defaultdict(F))
    for tag,mult in zip(labels,weights):
        if mult<=0:continue
        if tag[0]=="linear":
            _,i,j=tag
            weight=F(round(mult*den),den)
            if not weight:continue
            for name,q in eq[i][1].coef.items():factored[name][j]+=weight*q
        else:
            if tag[0]=="bank":
                name,k=bank["labels"][tag[1]];L=read(ARCH/name)["ldl"][k];n=len(L);arr=np.zeros((n,n),dtype=object)
                for i,rr in enumerate(L):arr[i,:i+1]=rr
                Q=arr@arr.T
            else:
                _,k,vec=tag;v=np.array(vec,dtype=object);Q=np.outer(v,v)
            n,dd,tab=raw["PSD"][k];ii,jj=np.triu_indices(n)
            va=Q[ii,jj]*np.where(ii==jj,1,2);co=tab.tocoo();nums=np.zeros(1031,dtype=object);np.add.at(nums,co.col,va[co.row]*co.data.astype(object))
            norm=max(abs(nums));weight=F(round(mult*den),den)
            if not weight:continue
            total+=np.array([-((-int(v)*grid*weight.numerator)//(norm*weight.denominator)) for v in nums],dtype=object)
        records.append([tag,str(weight)])
    for name,rows in factored.items():
        if name=="1":
            assert set(rows).issubset({0});q=sum(rows.values());total+=-((-q.numerator*grid)//q.denominator);continue
        mt,d=raw[name]
        for j,q in rows.items():
            l,r=mt.indptr[j:j+2]
            total[mt.indices[l:r]]+=np.array([-((-int(v)*grid*q.numerator)//(q.denominator*d)) for v in mt.data[l:r]],dtype=object)
    return dict(bound=F(int(max(total)),grid),records=records,key=key,box=b,mode=mode,grid=grid)
def solve_lp(key,mode,cycles):
    if not (HERE/"gate.json").exists():raise ValueError("gate")
    cs=domains()[key];b=cs["box"];geo,_=g.box_params(T,F(919,2500),clip(b));assert geo["y"].hi**2/25<T
    with gzip.open(HERE/"gram_bank.pkl.gz","rb") as file:bank=pickle.load(file)
    M,labels,eq,raw=make_rows(b,mode,bank);best=[];start=time.monotonic()
    for iteration in range(cycles):
        norm=abs(M).max(axis=1).toarray().ravel();assert min(norm)>0
        # The bank and eigenvector rows are already normalized before insertion.
        mat=sparse.diags(1/norm)@M
        aug=sparse.hstack((-mat,np.ones((mat.shape[0],1))),format="csr")
        res=linprog(np.r_[np.zeros(1031),-1.],A_ub=aug,b_ub=np.zeros(aug.shape[0]),A_eq=np.r_[np.ones(1031),0.][None,:],b_eq=[1.],
            bounds=[(0,None)]*1031+[(None,None)],method="highs-ipm",options={"threads":1,"time_limit":80,"primal_feasibility_tolerance":1e-10,"dual_feasibility_tolerance":1e-10})
        if not res.success:best.append(dict(status=res.message));break
        slack=res.x[-1];rec=dict(s=slack,seconds=time.monotonic()-start,count=M.shape[0]);best.append(rec)
        if slack<-1e-11:
            w=np.maximum(0,-res.ineqlin.marginals)/norm
            cert=exact_sum(key,b,mode,labels,w,eq,raw,bank);rec["exact_upper"]=cert["bound"]
            if cert["bound"]<0:
                save(f"lp_cert_{mode}_{key}.json",cert);break
        if iteration==cycles-1:break
        extra=split_negative(res.x[:-1],raw)
        if not extra:break
        M=sparse.vstack((M,sparse.csr_matrix(np.stack([v for _,v in extra]))),format="csr");labels.extend(tag for tag,v in extra)
    save(f"lp_{mode}_{key}.json",best);print(key,mode,best,flush=True)
if __name__=="__main__":
    if sys.argv[1]=="bank":make_bank()
    else:
        for key in sys.argv[1].split(","):solve_lp(key,sys.argv[2],int(sys.argv[3]))

