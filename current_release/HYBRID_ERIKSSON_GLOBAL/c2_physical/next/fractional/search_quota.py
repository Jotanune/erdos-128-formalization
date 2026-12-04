from audit_fraction import *
sys.path.insert(0,str(D.parent))
import cubic
import library as arm
import numpy as np
from scipy.optimize import minimize
B0=F(3,125);seed=53;L=F(1243,10000);U=F(3197,20000)
def row(t,h,coef,iv,d):
    v=np.asarray(iv,dtype=np.int64);ab=v[:,None]*v[None,:]
    Z=arm.tables()[t,h];K,E,S=Z[:3]
    tot=lambda a:a.sum(axis=(-2,-1),dtype=np.int64)
    isum=lambda x,f:np.einsum("...ij,ij->...",x,f,dtype=np.int64)
    first=np.einsum("...ij,i->...",K,v,dtype=np.int64)
    ratio=1 if t==4 else d
    ed=tot(E)
    prim=[4*d*d*tot(K),2*d*d*ed,d*d*ed+isum(E,ab),4*isum(K,ab),2*d*np.einsum("...ij,i->...",E,v,dtype=np.int64),2*d*np.einsum("...ij,j->...",S,v,dtype=np.int64),2*isum(S,ab),2*isum(Z[3],ab) if t==4 else ed*0]
    prim=[x.astype(object)*ratio for x in prim]
    if t==5:
        tri,M=cubic.cubetables()[h];prim += [4*d*d*first.astype(object),4*(M@np.prod(v[tri],axis=0)).astype(object)]
    den=math.lcm(*(x.denominator for x in coef))
    num=np.array([int(x*den) for x in coef],dtype=object)@np.stack(prim)
    return num,4*d*d*ratio*arm.DEN*den
def makevar(primal,t,h):
    Z=np.tensordot(arm.tables()[t,h],primal,axes=([1],[0]))/arm.DEN
    if t==5:
        tri,M=cubic.cubetables()[h];prob=primal@M/arm.DEN;ok=abs(prob)>1e-17
        return Z,tri[:,ok],prob[ok]
    return Z,None,None
def quadratic(Z,co):
    K,E,S=Z[:3];cons=co[0]*K.sum()+(co[1]/2+co[2]/4)*E.sum()
    lin=co[4]*E.sum(axis=1)/2+co[5]*S.sum(axis=0)/2;Q=(co[2]*E/4+co[3]*K+co[6]*S/2)
    if len(Z)==4:Q+=co[7]*Z[3]/2
    if len(co)>8:lin=lin+co[8]*K.sum(axis=1)
    return cons,lin,(Q+Q.T)/2
def optimize(co,cur,state):
    Z,tri,pr=state;c=np.asarray(co,float);cons,lin,J=quadratic(Z,c);n=len(lin)
    st=np.asarray(cur,float);u=tri
    if u is not None:i,j,k=u;A=c[9]*pr
    def fun(v):
        B=J@v;f=cons+v@(lin+B);g=lin+2*B
        if u is not None:
            vi,vj,vk=v[u];f+=np.dot(A,vi*vj*vk);g=g+np.bincount(i,A*vj*vk,n)+np.bincount(j,A*vi*vk,n)+np.bincount(k,A*vi*vj,n)
        return 1e5*f,1e5*g
    binary,prng=None,np.random.default_rng(seed)
    if n<=12:
        binary=min((fun(v)[0]/1e5,tuple(v)) for v in arm.sign_list(n)); seeds=[np.asarray(binary[1]),st]
    else:seeds=[st,np.sign(st),np.zeros(n)]
    best=(np.inf,None)
    for start in seeds:
        z=minimize(fun,start,method="L-BFGS-B",jac=True,bounds=[(-1.,1.)]*n,options={"ftol":1e-14,"gtol":1e-9,"maxiter":100}).x
        v=np.rint(z*100).astype(int);val=fun(v/100)[0]/1e5
        if val<best[0]:best=(val,v.tolist())
    return best,binary,fun(st)[0]/1e5
def main():
    start=time.monotonic();z,r=first();path=H/"c2_global"/"ratchet"/"c3w240c_primal.npz"
    p=[max(F(0),F.from_float(float(t))) for t in np.load(path)["primal"]];sumw=sum(p);p=[z/sumw for z in p]
    denom=math.lcm(*(x.denominator for x in p));pw=np.array([int(x*denom) for x in p],dtype=object);p=np.array(list(map(float,p)))
    w0=json.loads((M/"quota_binary_c3w240.json").read_bytes());p0=[F(int(x),int(w0["den"])) for x in w0["normalized_rational_weights"]];p0=np.array(list(map(float,p0)))
    seeds={};cube=[]
    for f in D.parent.glob("*_cubic.json"):
        for record in json.loads(f.read_bytes()):
            _,h,ell,a,k,j,sg=record["label"].split("_");v=[1 if x=="+" else -1 for x in sg]
            seeds[int(h),ell,int(a),int(k),j,tuple(v)]=None
    for rec in z["rows"][:40]:
        if rec["t"]!=5:continue
        for j in ("1/3","-1/3"):seeds[rec["h"],rec["ell"],rec["a"],rec["k"],j,tuple(np.array(rec["v"])/100)]=None
    H4=next(i for i,A in enumerate(arm.gen_tf_graphs_up_to(4)[4][1]) if all(sum(r)==1 for r in A))
    tasks=[]
    for (h,ell,a,k,j,v) in seeds:tasks.append((5,h,ell,a,k,j,list(v)))
    for ell in ("1/28","1/14","1/8","1/4","1/2"):
        for a,k in arm.VERTS+[(0,0)]:tasks.append((4,H4,ell,a,k,"0",[-1]*9))
    memo={};records=[];best_by_t={};tested={}
    for t,h,ell,a,k,j,st in tasks:
        if (t,h) not in memo:memo[t,h]=makevar(p,t,h)
        cf=cubic.coefs(B0,F(ell),a,k,F(j),L,U) if t==5 else arm.coeff(t,B0,F(ell),a,k,U)
        if cf is None:continue
        (val,v),binary,initial=optimize(cf,st,memo[t,h])
        tested[t]=tested.get(t,0)+1
        if val>=-1e-11 or not any(abs(i)<100 for i in v):continue
        if binary and val>=binary[0]-1e-10:continue
        num,den=row(t,h,cf,v,100);marg=F(int(num@pw),den*denom)
        assert abs(float(marg)-val)<2e-12
        vals=dict(t=t,h=h,a=a,k=k,ell=ell,j=j,sign=v,price=str(marg),display=float(marg),binary_min_float=binary[0] if binary else None,start_price=initial)
        records.append(vals)
    records.sort(key=lambda r:F(r["price"]))
    for t in [4,5]:best_by_t[t]=next((u for u in records if u["t"]==t),None)
    out=dict(energy=[str(L),str(U)],beta=str(B0),primal=path.name,sha256=hashlib.sha256(path.read_bytes()).hexdigest(),tested=tested,found={t:sum(z["t"]==t for z in records) for t in (4,5)},examples=records,seconds=time.monotonic()-start)
    (D/"fractional_cubic_matching.json").write_text(json.dumps(out,indent=2),encoding="utf-8")
    print(best_by_t,out["found"],out["seconds"])
if __name__=="__main__":main()

