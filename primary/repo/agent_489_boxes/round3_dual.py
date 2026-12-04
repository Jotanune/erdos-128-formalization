import os
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[key] = "3"
from round3_xy_sdp import *
import inspect, math
from collections import defaultdict
class Expr:
    def __init__(self,coef):self.coef=coef
    @staticmethod
    def cast(v):return v if isinstance(v,Expr) else Expr({"1":F(v)})
    def __mul__(self,v):return Expr({k:z*F(v) for k,z in self.coef.items()})
    __rmul__=__mul__
    def __truediv__(self,v):return self*F(1,v)
    def __add__(self,v):
        d=self.coef.copy()
        for k,a in self.cast(v).coef.items():d[k]=d.get(k,0)+a
        return Expr(d)
    __radd__=__add__
    def __neg__(self):return self*(-1)
    def __sub__(self,v):return self+-self.cast(v)
    def __rsub__(self,v):return self.cast(v)+-self
def exact_anchor(d,xl,xh):
    a,b,c0,e,m,n=[d["anc"+str(i)] for i in range(6)]
    xx=2*(b+a-2*m);yy=2*(c0+a-2*n);xy=e-b-c0+a
    for u,v in [(0,F(1,2)/(1-xh)),(1,(F(1,2)-xl)/(1-xl)),(0,1),(1,F(1,2))]:
        yield a+u*(b-a-xx)+v*(c0-a-yy)+u*u*xx+v*v*yy+u*v*xy
def recipes(raw,aux,b,reg,alt=False,products=False):
    sym=lambda k:Expr({k:F(1)})
    d={k:sym(k) for k in raw if k!="PSD"}
    f={key:{k:sym(key+k) for k in tab} for key,tab in zip(("main","aux"),aux)}
    src=inspect.getsource(local)+"\n"+inspect.getsource(system)
    src=src.replace("geo_rows(d,b)","geo_rows(d,b,F)")
    src=src.replace("sp.csr_matrix(","Expr.cast(").replace("float(","F(").replace("map(float,b[0])","b[0]")
    for num,v in [(".151","F(151,1000)"),("1.5","F(3,2)"),("1.25","F(5,4)"),(".25","F(1,4)"),(".5","F(1,2)")]:src=src.replace(num,v)
    ns=globals().copy();ns["anchor"]=exact_anchor;exec(src,ns)
    return ns["system"](d,f,b,alt,reg,products)
def data():
    with gzip.open(D/"round3_integer_base.pkl.gz","rb") as f:raw=pickle.load(f)
    with gzip.open(D/"round3_integer_features.pkl.gz","rb") as f:aux=pickle.load(f)
    raw.update(tables_exact())
    return raw,aux
def ceildiv(a,b):return -((-a)//b)
def verify(cert,vector=False):
    start=time.monotonic();raw,aux=data()
    boxes=targets();b=decode(cert["box_override"]) if "box_override" in cert else boxes[cert["case"]];assert cert["phase"] in ("pilot","alt","localized","cuts")
    if cert["phase"]=="cuts":
        geom,_=g.box_params(T,A,clip(b));assert geom["j"].hi/geom["y"].lo**2<F(1243,10000)
    eq=recipes(raw,aux,b,cert["branch"],cert["phase"]!="pilot",cert["phase"] in ("localized","cuts"))
    vals={k:v for k,v in raw.items() if k!="PSD"}
    for kind,tab in zip(("main","aux"),aux):
        vals.update({kind+k:(sp.csr_matrix(a),d) for k,(a,d) in tab.items()})
    owner=np.array(cert["owner"],dtype=np.int64) if "owner" in cert else feats()["owner"]
    K=len(owner);assert "owner" not in cert # use the enumerated refinements
    den=int(cert["mult_den"]);S=int(cert["factor_den"]);scale=10**14
    assert den>0 and S>0 and len(cert["ldl"])==len(raw["PSD"])==63
    assert len(cert["linear"])==len(eq)==2 and cert["branch"] in ("small","large","any")
    totals=[np.zeros(n,dtype=object) for n in (N,K)]
    for side,family in enumerate(eq):
        coeff=defaultdict(lambda:defaultdict(F));const=F(0)
        for group,j,wt in cert["linear"][side]:
            assert wt>=0 and 0<=group<len(family)
            _,expr=family[group]
            for key,v in expr.coef.items():
                if not v:continue
                if key=="1":assert j==0;const+=v*wt/den
                else:coeff[key][j]+=v*wt/den
        totals[side]+=ceildiv(const.numerator*scale,const.denominator)
        for key,sub in coeff.items():
            B,db=vals[key]
            for row,fac in sub.items():
                assert 0<=row<B.shape[0]
                if not fac:continue
                l,r=B.indptr[row:row+2];t=B.data[l:r];idx=B.indices[l:r];aa=fac.numerator*scale;bb=fac.denominator*db
                totals[side][idx]+=np.array([ceildiv(int(v)*aa,bb) for v in t],dtype=object)
    assert len(cert["ldl"])==len(raw["PSD"])
    piv=[]
    for factor,(n,denom,mat) in zip(cert["ldl"],raw["PSD"]):
        L=np.zeros((n,n),dtype=object)
        assert len(factor)==n
        for i,row in enumerate(factor):
            assert len(row)==i+1 and row[i]>=1
            L[i,:i+1]=row
        piv.extend(int(v)**2 for v in L.diagonal())
        # Unit lower matrix is L_ij/L_jj; D_j=L_jj^2/S^2 exactly.
        Q=L@L.T;ii,jj=np.triu_indices(n)
        flat=Q[ii,jj]*np.where(ii==jj,1,2)
        co=mat.tocoo();res=np.zeros(N,dtype=object)
        np.add.at(res,co.col,flat[co.row]*co.data.astype(object))
        totals[0]+=np.array([ceildiv(scale*int(r),denom*S*S) for r in res],dtype=object)
    if cert["phase"]!="pilot":
        with gzip.open(D/("round3_integer_cuts.pkl.gz" if cert["phase"]=="cuts" else "round3_integer_alt.pkl.gz"),"rb") as file:extensions=pickle.load(file)
        assert len(cert["extra"])==len(extensions)==2
        for wt,tb,key in zip(cert["extra"],extensions,("P_H5","P_H4")):
            assert len(wt)==len(tb["rows"])
            upper=np.zeros(len(tb["owner"]),dtype=object)
            for mult,(nums,bden) in zip(wt,tb["rows"].values()):
                assert mult>=0
                if mult:upper+=np.array([ceildiv(int(v)*mult*scale,bden*den) for v in nums],dtype=object)
            mat,md=raw[key];ss=np.empty(mat.shape[0],dtype=object)
            for i in range(len(ss)):ss[i]=max(upper[tb["owner"]==i])
            co=mat.tocoo();pp=np.zeros(N,dtype=object);np.add.at(pp,co.col,ss[co.row]*co.data.astype(object))
            totals[0]+=np.array([ceildiv(v,md) for v in pp],dtype=object)
    final=totals[0][owner]+totals[1]
    if vector:
        upper=np.full(N,min(final)-1,dtype=object);np.maximum.at(upper,owner,final)
        return upper
    return dict(bound=F(int(max(final)),scale),worst=int(final.argmax()),types=N,refinements=K,
        min_LDL_pivot=F(min(piv),S*S),seconds=time.monotonic()-start)
def propose(case,reg,tag="pilot",box_override=None,numeric_path=None,trail=""):
    base=load();f=feats();b=targets()[case] if box_override is None else box_override
    path=numeric_path or D/f"round3_{tag}_{case}_{reg}.npz";z=np.load(path)["dual"]
    K=len(f["owner"]);ofs=1+N+K
    if tag in ("localized","cuts"):base.update({k:v/den for k,(v,den) in tables_exact().items()})
    rows=system(base,f,b,tag!="pilot",reg,tag in ("localized","cuts"));linear=[];den=10**12
    for group in rows:
        rec=[]
        for i,(name,mt) in enumerate(group):
            mt=mt.copy().tocsr();mt.eliminate_zeros()
            for j in np.flatnonzero(np.diff(mt.indptr)>0):
                w=round(max(0.,z[ofs])*den);ofs+=1
                if w:rec.append([i,int(j),w])
        linear.append(rec)
    S=10**10;ldl=[]
    for n,dd,mat in base["PSD"]:
        ii,jj=np.triu_indices(n);order=np.lexsort((ii,jj));ii,jj=ii[order],jj[order]
        Q=np.zeros((n,n));q=z[ofs:ofs+len(ii)]/np.where(ii==jj,1.,np.sqrt(2.));ofs+=len(ii)
        Q[ii,jj]=q;Q[jj,ii]=q
        eig=np.linalg.eigvalsh(Q);lo=eig[0];Q+=np.eye(n)*(max(0.,-lo)+1e-14*max(1.,abs(eig[-1])))
        L=np.rint(np.linalg.cholesky(Q)*S).astype(np.int64)
        for j in range(n):L[j,j]=max(1,L[j,j])
        ldl.append([r[:j+1].tolist() for j,r in enumerate(L)])
    extra=[]
    if tag!="pilot":
        with gzip.open(D/("round3_integer_cuts.pkl.gz" if tag=="cuts" else "round3_integer_alt.pkl.gz"),"rb") as file:extensions=pickle.load(file)
        for tb in extensions:
            ofs+=max(tb["owner"])+1+len(tb["owner"])
            h=len(tb["rows"])
            extra.append([round(max(0.,v)*den) for v in z[ofs:ofs+h]]);ofs+=h
    assert ofs==len(z)
    cert=dict(case=case,branch=reg,phase=tag,mult_den=den,factor_den=S,linear=linear,ldl=ldl,extra=extra)
    if box_override is not None:cert["box_override"]=box_override
    res=verify(cert);assert res["seconds"]<=60
    if res["bound"]<0:save(f"round3_cert_{case}_{reg}.json",cert)
    else:save(f"round3_candidate_{tag}_{case}_{reg}{trail}.json",cert)
    save(f"round3_bound_{tag}_{case}_{reg}{trail}.json",res);print(case,reg,res,flush=True)
if __name__=="__main__":
    for key in sys.argv[1].split(","):
        for reg in ("small","large"):propose(key,reg)

