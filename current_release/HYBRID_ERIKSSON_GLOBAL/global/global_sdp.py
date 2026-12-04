from common import *
from separation import scan,vector
from realizability import scan7,vector7
from density_split import density_tables
from collections import defaultdict
import clarabel
sys.path.insert(0,str(D.parent/"audit"))
from upt import strengthened_theta

def ucoeff(beta,delta,k,lam,cap=None):
    if cap is None:return list(erik.up_coeffs_exact(beta,delta,k,lam,False))
    if cap=="mantel":return list(erik.up_coeffs_exact(beta,delta,k,lam,True))
    t=strengthened_theta(beta,delta,k,lam,cap);a2=t/(2*lam);a1=1-t;a0=t*lam/2
    return [F(1,2)-delta,F(1,2)+delta,a0/2,-4*beta*a0-2*beta,-4*beta*a1,-4*beta*a2-2*beta,k,-k+a2/2,-delta+a1/2]
def bandspec(cfg):
    return {"B":(F(151,500),F(3197,10000)),"E":(F(151,500),F(3197,10000)),"EG":(F(151,500),F(3197,10000)),"EL":(F(151,500),F(31,100)),"ER":(F(31,100),F(3197,10000))}.get(cfg)
def build(cfg,threshold=T,extra=None):
    data=loadp("physical.pkl.gz");grams=loadp("gram.pkl.gz");b=threshold
    rawmat=[];inames=[];S=[];C=[];catalog=[];band=bandspec(cfg)
    worldwide=cfg in ("GU","GUL","GUR")
    degree_hi=F(2,5) if worldwide else F(919,2500)
    if worldwide:band={"GU":(8*b,F(1,2)),"GUL":(8*b,F(3,10)),"GUR":(F(3,10),F(1,2))}[cfg]
    def row(name,V,coeff=None,den=40320):
        if coeff is None:coeff=[F(1)]
        V=np.asarray(V);V=V.reshape(410,-1,len(coeff))
        mat=V@np.array(coeff,dtype=float)/den
        for j in range(mat.shape[1]):
            S.append(mat[:,j]);catalog.append((name,j,"linear",list(map(str,coeff)),den))
    def psd(name,V,coeff=None,den=40320,ordinary=False):
        if coeff is None:coeff=[F(1)]
        ar=V if ordinary else np.asarray(V)@np.array(coeff,dtype=float)
        ar=sparse.csr_matrix(ar);n=math.isqrt(ar.shape[1]);assert n*n==ar.shape[1]
        l,r=np.triu_indices(n);perm=np.lexsort((l,r));l,r=l[perm],r[perm]
        mat=(ar[:,l*n+r]+ar[:,r*n+l])*.5/den
        # exact diagonal/off-diagonal scale is tracked separately
        rawmat.append((n,mat.tocsr(),ordinary));inames.append((name,"PSD",list(map(str,coeff)),den))
    for (t,i),v in grams.items():psd(f"gram_{t}_{i}",v,ordinary=True)
    edens=np.array([sum(map(sum,A)) for A in graphs()[8][1]])
    row("lower_density",np.stack((edens,np.full(410,56)),axis=1),[1,-8*b],den=56)
    for k in ("edgeb ase".replace(" ",""),"nebase","edgesh","nesh","v9"):psd(k,data[k],[1,-b])
    for k in ("k1","v6","v8a","v8b"):row(k,data[k],[1,-b])
    cert=json.loads((EXT/"certificates"/"erdos128_n8_31_1250.json").read_bytes());dks=[(F(0),F(0)),(F(0),F(1,2)),(F(1,2),F(0)),(F(-1,2),F(0))]
    e2l=list(map(F,("1/100","1/40","1/20","1/12","1/8","1/5","3/10","1/2","4/5")))
    ls34=list(map(F,("1/50","1/25","3/50","2/25","1/10","13/100","17/100","11/50","3/10","9/20")))
    for lam in e2l:
        for delta,k in dks:
            c=ucoeff(b,delta,k,lam,"mantel");row("e2lin",data["e2lin"],c);psd("e2sos",data["e2sos"],c)
            if band and cfg!="B":
                cap=ucoeff(b,delta,k,lam,band[1]);row("e2lin",data["e2lin"],cap);psd("e2sos",data["e2sos"],cap)
    for t in map(F,("1/25","2/25","7/50","11/50","7/20","11/20")):
        q0=t*(1+2*t)/(2*(1+t)**2);q2=(1+2*t+3*t*t)/(2*t*(1+t)**2);q4=-1/(2*t*(1+t)**2)
        for delta,k in dks:
            a=F(1,2)+delta
            row("quartic",data["quartic"],[-4*b*q0-2*b,-4*b*q2-2*b,-4*b*q4,q0/2,q2/2-k,q4/2,1-a,a,k,-delta])
    for t in (3,4):
        for i,rs in enumerate(cert[f"rule{t}_specs"]):
            key=f"t{t}_{i}"
            for lam in ls34:
                for delta,k in dks:
                    co=ucoeff(b,delta,k,lam,"mantel" if rs["is_bip"] else None);row(key,data[key],co)
                    if band and cfg!="B" and rs["is_bip"]:row(key,data[key],ucoeff(b,delta,k,lam,band[1]))
    other={}
    def newrow(key,v,q):
        other[key]=(v,q);row(key,v,den=q)
    if band:
        lo,hi=band;aa,ee=density_tables()
        for i in range(len(aa)):
            newrow("density_lo_"+str(i),lo.denominator*ee[i]-lo.numerator*aa[i],28*lo.denominator)
            newrow("density_hi_"+str(i),hi.numerator*aa[i]-hi.denominator*ee[i],28*hi.denominator)
        if cfg!="B":
            ans=rd("separation.json")["scan"][str(not worldwide)];seen=set()
            for item in ans:
                key=tuple(item[k] for k in ("t","ti","I","J","alpha","gamma","sign","law"))
                if key not in seen:
                    seen.add(key);newrow("allocation_"+str(key),*vector(item,b))
            for item in rd("seven_independent.json"):newrow("ind7_"+str(item["h"]),*vector7(item,degree_hi))
            bl=json.loads((D.parent/"structural"/"moment_rows.json").read_text())
            for key in ("residual_values","flat_values"):
                z=list(map(F,bl[key]));den=math.lcm(*(v.denominator for v in z));newrow(key,np.array([int(v*den) for v in z],dtype=np.int64),den)
    if cfg in ("EL","ER","EG") or worldwide:
        from degree_rows import degree_rows
        for key,v,den in degree_rows(b,degree_hi):newrow(key,v,den)
        sys.path.insert(0,str(D.parent/"structural"))
        from degree_products import degree_pair_rows
        for key,v,den in degree_pair_rows(lo=4*b,hi=degree_hi):newrow(key,v,den)
    if extra:
        for i,(tag,z) in enumerate(extra):
            if tag=="alloc":newrow("cut_alloc_"+str(i),*vector(z,b))
            if tag=="ind":newrow("cut_ind_"+str(i),*vector7(z))
    return np.stack(S),catalog,rawmat,inames,other

def solve(cfg,b,extra=None):
    start=time.monotonic();S,catalog,raw,names,other=build(cfg,b,extra)
    M=410;ss=np.maximum(np.max(abs(S),axis=1),1e-12);linear=S/ss[:,None]
    mats=[sparse.csr_matrix(np.r_[np.ones(M),0][None,:]),sparse.hstack((-sparse.eye(M),np.zeros((M,1)))),sparse.hstack((-sparse.csr_matrix(linear),np.ones((len(S),1))))]
    rhs=[np.ones(1),np.zeros(M),np.zeros(len(S))];cones=[clarabel.ZeroConeT(1),clarabel.NonnegativeConeT(M),clarabel.NonnegativeConeT(len(S))]
    grscale=[]
    for n,mat,ordinary in raw:
        l,r=np.triu_indices(n);p=np.lexsort((l,r));l,r=l[p],r[p]
        scale=max(np.max(abs(mat.data)),1e-12);grscale.append(scale)
        rr=(mat@sparse.diags(np.where(l==r,1,np.sqrt(2.))/scale)).T.tocsr()
        right=np.zeros(len(l)) if ordinary else (l==r).astype(float)
        mats.append(sparse.hstack((-rr,right[:,None])));rhs.append(np.zeros(len(l)));cones.append(clarabel.PSDTriangleConeT(n))
    A=sparse.vstack(mats,format="csc");params=clarabel.DefaultSettings();params.max_threads=1;params.time_limit=220;params.max_iter=85;params.verbose=False
    params.tol_gap_abs=1e-9;params.tol_gap_rel=1e-9;params.tol_feas=1e-9;params.chordal_decomposition_enable=False
    if os.environ.get("HYBRID_FULL_CLARABEL")=="yes":
        v=clarabel.DefaultSolver(sparse.csc_matrix((411,411)),np.r_[np.zeros(M),-1.],A,np.concatenate(rhs),cones,params).solve()
    else:
        import scs
        from types import SimpleNamespace
        # SCS lower-column svec ordering equals upper-row ordering for symmetric M.
        axes=list(range(1+M+len(S)));offset=len(axes)
        for n,mat,ord0 in raw:
            l,r=np.triu_indices(n);to_col=np.lexsort((l,r));axes.extend(offset+np.argsort(to_col));offset+=len(l)
        axes=np.asarray(axes)
        aa=A[axes].tocsc();bb=np.concatenate(rhs)[axes]
        kw=dict(eps_abs=5e-7,eps_rel=5e-7,max_iters=6000,time_limit_secs=70. if cfg in ("EL","ER","EG") else 150.,verbose=False)
        sol=scs.solve(dict(A=aa,b=bb,c=np.r_[np.zeros(M),-1.]),dict(z=1,l=M+len(S),s=[n for n,_,_ in raw]),use_indirect=cfg not in ("EL","ER","EG"),**kw)
        info=sol["info"];inv=np.argsort(axes)
        v=SimpleNamespace(x=sol["x"],z=sol["y"][inv],status=info["status"],obj_val_dual=info["dobj"],solve_time=info["solve_time"]/1000,r_prim=info["res_pri"],r_dual=info["res_dual"],iterations=info["iter"])
    w=np.array(v.x)[:-1];y=np.array(v.z);off=1+M;dual=y[off:off+len(S)]/ss;off+=len(S)
    residual=dual@S
    for gscale,(n,mat,ord0) in zip(grscale,raw):
        l,r=np.triu_indices(n);p=np.lexsort((l,r));l,r=l[p],r[p]
        y0=y[off:off+len(l)]*np.where(l==r,1,np.sqrt(2.))/gscale;off+=len(l)
        residual+=mat@y0
    z=dict(cfg=cfg,beta=str(b),status=str(v.status),s=v.x[-1],objective_dual=v.obj_val_dual,seconds=v.solve_time,total_seconds=time.monotonic()-start,
        normalized_numerical_dual_ceiling=float(max(residual)),max_scalar_violation=float(max(0.,-min(S@w))),residual_primal=v.r_prim,residual_dual=v.r_dual,physical_rows=len(S),
        psd_blocks=len(raw),min_weight=float(w.min()),density=float(w@np.array([sum(map(sum,a))/56 for a in graphs()[8][1]])),iterations=v.iterations)
    tag=f"{cfg}_{b.numerator}_{b.denominator}"+("_cuts" if extra else "");write(tag+".json",z)
    np.savez_compressed(D/(tag+".npz"),primal=w,dual=y,scalars=ss,grams=grscale);savep(tag+"_catalog.pkl.gz",(catalog,names,other));print(z,flush=True)
    return z,w
if __name__=="__main__":
    for cfg in sys.argv[1].split(","):solve(cfg,F(sys.argv[2]) if len(sys.argv)>2 else T)






