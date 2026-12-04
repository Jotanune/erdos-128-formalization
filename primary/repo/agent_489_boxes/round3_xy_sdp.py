import os
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[key] = "3"
from round3_features import *
from scipy import sparse as sp
import clarabel, time, argparse, warnings
from guards import g
from forest import decode
from round3_box_products import geo_rows,tables_exact
N=1031
def targets():
    initial=read(D/"pending_123.json")
    out={str(k):decode(initial[k][0]) for k in read(D/"round3_entry.json")["origins"]}
    for v in read(D/"round2_atoms_6.json"):
        if v["parent"] in ("72.2","72.3","78.2"):out[v["parent"]]=decode(v["box"])
    return out

def clip(b):
    x,z,i,L=b
    return ((x[0],min(x[1],F(4339,10000))),z,(max(i[0],F(411,10000)),i[1]),L)

def local(d,f,b):
    b=clip(b); (xl,xh),(zl,zh),(il,ih),(ll,lh)=b
    a,why=g.box_params(T,A,b)
    if a is None:raise ValueError((b,why))
    R=[]
    def add(name,m):R.append((name,sp.csr_matrix(m)))
    H=d["P_H4"]; H5=d["P_H5"]; xv=d["P_x_H5"]
    add("x_lo",xv-float(xl)*H5);add("x_hi",float(xh)*H5-xv)
    p,i,j,C,xx,yy,xy=[d["P_"+k+"_H4"] for k in ("P","i","j","eXY","x2","y2","2xy")]
    xy=xy/2
    for name,row,lo,hi in (
        ("i",i,max(il,a["i"].lo),min(ih,a["i"].hi)),
        ("j",j,a["j"].lo,a["j"].hi),
        ("C",C,xl*(1-xl)*ll,xh*(1-xh)*lh),
        ("P",p,max(F(151,1000),il+xl*(1-xl)*ll),min(F(3197,20000),ih+xh*(1-xh)*lh))):
        add(name+"lo",row-float(lo)*H);add(name+"hi",float(hi)*H-row)
    add("Ll",C-float(ll)*xy);add("Lh",float(lh)*xy-C)
    add("B09",i+float(F(3,20))*(p-.151*H)-float(I)*H)
    small=xh<=F(3,8)
    psi=(1.5*xx-1.25*(xx+xy)+float(F(9,32))*H if small else .25*(xx+xy)-.5*xx)
    ja=4*float(T)*yy;jb=float(I-T)*H+psi
    # Interpolate min(I, I+psi-T); endpoints are monotone on each root.
    if g.psi_exact(xl,small)<=T:upper=lower=jb
    elif g.psi_exact(xh,small)>=T:upper=lower=float(I)*H
    else:
        lower=float(min(I,I+g.psi_exact(xh,small)-T))*H;upper=jb
        add("z_hi_flat",float(1-zh)*ja+float(zh*I)*H-j)
    add("z_lo",j-float(1-zl)*ja-float(zl)*lower)
    add("z_hi",float(1-zh)*ja+float(zh)*upper-j)
    if xl>=F(3,8) and il>=F(411,10000):
        x,y,q,h,t,L,mu,s=[a[k] for k in ("x","y","q","h","t","L","mu","s")]
        H0=(((1-L)*(t-h*L)-h*L.sq())/q).lo
        hw=((h/q)/(y*x.sq())).lo
        w=f["main"]["yWW"];dw=f["main"]["ydW"]
        J= float(mu.hi)-float(1/(x.hi*y.hi**2))*dw
        B=(T/y.sq()).lo
        k0=max(F(0),min((mu-a["dmax"]*q).lo,((t-h*L)/q).lo))
        for t0 in range(5):
            th=s.hi*F(t0,10)
            sl=q.lo+B*s.hi/(s.hi-th)**2;off=-B*th**2/(s.hi-th)**2
            add(f"H{t0}",J-float(sl*H0+off)-float(sl*hw)*w)
            add(f"H0_{t0}",J-float(sl*k0+off))
        add("H_cubic",float(c*q.hi-H0)-float(hw)*w)
    return R,b

def anchor(d,xl,xh):
    pts=np.array([(0,0),(1,0),(0,1),(1,1),(.5,0),(0,.5)])
    basis=lambda x,y: [1,x,y,x*x,x*y,y*y]
    a=np.array([basis(*p) for p in pts]).T
    for u,v in [(0,.5/(1-xh)),(1,(.5-xl)/(1-xl)),(0,1),(1,.5)]:
        coeff=np.linalg.solve(a,basis(u,v))
        yield sum(z*d["anc"+str(t)] for t,z in enumerate(coeff) if abs(z)>1e-14)

def system(d,f,b,alt,reg,products=False):
    rows,b=local(d,f,b);main=f["main"];extras=f["aux"]
    if products:rows.extend(geo_rows(d,b))
    for k in ("L_opt","L_deg","G_nmove_0","G_nmove_1","G_cut1","G_cut2","G_ecut","G_enmoveA","G_enmoveB"):rows.append((k,d[k]))
    geom_n=len(rows)
    rows.extend([("Half_Y",d["P_j_H4"]-4*float(T)*d["P_y2_H4"]),("Half_prop",d["E_prop"]-float(T)*d["Y_prop"])])
    rows.extend(("anchored",v) for v in anchor(d,*map(float,b[0])))
    for k,v in main.items():
        if k.startswith(("floor","window","cross","swap","root","C26")) or (alt and (k.startswith("alt") or k=="parity")):rows.append((k,sp.csr_matrix(v)))
    marked=[]
    for k,v in extras.items():
        if k.startswith("threshold") or k.startswith(("RX","RY")) or (reg=="small" and k.startswith("sat")) or (reg=="large" and k[:2] in ("UX","UY")):marked.append((k,sp.csr_matrix(v)))
    if reg in ("small","large"):
        marked.append(("regime",sp.csr_matrix(extras["regime"]*(1 if reg=="large" else -1))))
    else:assert reg=="any"
    return rows,marked

def optimize(d,f,b,alt,reg,tlim,interior=False,products=False,refined=False):
    if refined:
        geom,_=g.box_params(T,A,clip(b));assert geom["j"].hi/geom["y"].lo**2<F(1243,10000)
    if products and "geo_1_1" not in d:
        d.update({k:v/den for k,(v,den) in tables_exact().items()})
    rows,marked=system(d,f,b,alt,reg,products)
    K=len(f["owner"]); n=N+K+1
    zero=sp.csc_matrix
    def block(a,l,r):return sp.hstack([a,l,sp.csr_matrix(r)],format="csc")
    owner=sp.coo_matrix((np.ones(K),(f["owner"],np.arange(K))),shape=(N,K))
    norms=block(sp.csr_matrix(np.ones((1,N))),zero((1,K)),[[0]])
    link=block(-sp.eye(N),owner,zero((N,1)))
    pos=block(zero((K,N)),-sp.eye(K),np.full((K,1),.01) if interior else zero((K,1)))
    cones=[clarabel.ZeroConeT(1+N),clarabel.NonnegativeConeT(K)]
    mats=[sp.vstack([norms,link]),pos];tags=[]
    for group,tag in [(rows,"base"),(marked,"marked")]:
        rr=sp.vstack([v for k,v in group],format="csr");rr.eliminate_zeros()
        # A family conditioned on an unlabelled pattern consists of many
        # disjoint events. Normalize slack by its number of rows. The
        # zero level remains precisely the original feasibility question.
        sl=np.concatenate([np.full(v.shape[0],1/v.shape[0]) for k,v in group]); nonempty=np.diff(rr.indptr)>0
        rr=rr[nonempty]
        tags.extend((tag,k,int(v.shape[0])) for k,v in group)
        nr=rr.shape[0]
        if tag=="base":mats.append(block(-rr,zero((nr,K)),sl[nonempty,None]))
        else:mats.append(block(zero((nr,N)),-rr,sl[nonempty,None]))
        cones.append(clarabel.NonnegativeConeT(nr))
    for nf,den,mat in d["PSD"]:
        ii,jj=np.triu_indices(nf);order=np.lexsort((ii,jj))
        rr=mat[order].multiply(np.where(ii[order]==jj[order],1.,np.sqrt(2.))[:,None]/den).tocsr()
        shift=(.1*(ii[order]==jj[order])).reshape(-1,1) if interior else zero((len(order),1))
        mats.append(block(-rr,zero((len(order),K)),shift))
        cones.append(clarabel.PSDTriangleConeT(nf))
    M=sp.vstack(mats,format="csc")
    if alt:
        assert (D/"round3_alt_gate.json").exists()
        with gzip.open(D/("round3_alt_cuts.pkl.gz" if refined else "round3_alt.pkl.gz"),"rb") as af:extensions=pickle.load(af)
        sizes=[len(tb["owner"]) for tb in extensions];extra=sum(sizes)
        M=sp.hstack((M[:,:-1],zero((M.shape[0],extra)),M[:,-1]),format="csc")
        n+=extra
        offset=N+K
        fresh=[]
        for tb,size,project in zip(extensions,sizes,("P_H5","P_H4")):
            hs=tb["num_primary"];assert d[project].shape==(hs,N)
            link=sp.coo_matrix((np.ones(size),(tb["owner"],np.arange(size))),shape=(hs,size))
            fresh.append(sp.hstack((-d[project],zero((hs,offset-N)),link,zero((hs,n-offset-size)))))
            cones.append(clarabel.ZeroConeT(hs))
            fresh.append(sp.hstack((zero((size,offset)),-sp.eye(size),zero((size,n-offset-size-1)),np.full((size,1),.01) if interior else zero((size,1)))))
            cones.append(clarabel.NonnegativeConeT(size))
            rr=sp.csr_matrix(np.stack(list(tb["rows"].values())));h=rr.shape[0]
            fresh.append(sp.hstack((zero((h,offset)),-rr,zero((h,n-offset-size-1)),np.ones((h,1)))))
            cones.append(clarabel.NonnegativeConeT(h));offset+=size
        M=sp.vstack((M,*fresh),format="csc")
    rhs=np.zeros(M.shape[0]);rhs[0]=1;objective=np.zeros(n);objective[-1]=-1
    st=clarabel.DefaultSettings();st.verbose=False;st.max_threads=3;st.time_limit=tlim;st.max_iter=160
    st.tol_feas=2e-9;st.tol_gap_abs=2e-9;st.tol_gap_rel=2e-9
    start=time.monotonic();solver=clarabel.DefaultSolver(zero((n,n)),objective,M,rhs,cones,st);sol=solver.solve()
    xx=np.array(sol.x)
    return dict(status=str(sol.status),s=float(xx[-1]),primal_residual=sol.r_prim,dual_residual=sol.r_dual,
        dual_objective=sol.obj_val_dual,seconds=time.monotonic()-start,iterations=sol.iterations,
        scalar_rows=sum(t[2] for t in tags),nvar=n,branch=reg),xx,np.array(sol.z)

def diagnose(d,f,v):
    phi=v[:N];m=f["main"];x=float(d["x_vec"]@phi);y=1-x;cr=float(d["eXY_vec"]@phi)
    n=lambda k:float(m[k]@phi)
    return dict(x=x,i=float(d["i_vec"]@phi),P=float(d["P_vec"]@phi),j=float(d["j_vec"]@phi),C=cr,
        C5Y=n("C5Y"),C5Y_cond=n("C5Y")/y**5,sharedX=n("sharedX"),edgeXoverlap=n("edgeXoverlap"),
        variance_W=n("yWW")/(x*x*y)-(cr/(x*y))**2,parity=n("parity"),covered=n("C5cover"),xC5Y=n("xC5Y"),
        U_mass=float(f["aux"]["U_mass"]@v[N:N+len(f["owner"])]),min_phi=float(min(phi)),normalization=float(sum(phi)))
def run(args):
    gate=read(D/"round3_gate.json");assert gate["pass"] and (CP/"cp4_historical_audit.json").exists()
    d=load();f=feats();boxes=targets()
    for key in args.cases.split(","):
        for reg in args.regimes.split(","):
            label=f"round3_{args.phase}_{key}_{reg}"
            start=time.monotonic()
            res,xx,zz=optimize(d,f,boxes[key],args.phase=="alt",reg,args.seconds,interior=args.phase=="alt")
            res.update(id=key,box=clip(boxes[key]),profile=diagnose(d,f,xx))
            np.savez_compressed(D/(label+".npz"),primal=xx,dual=zz)
            save(label+".json",res);print(key,reg,res["status"],res["s"],round(time.monotonic()-start,2),flush=True)
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("phase",choices=["pilot","alt"]);p.add_argument("cases");p.add_argument("--regimes",default="small,large");p.add_argument("--seconds",type=int,default=53);run(p.parse_args())

