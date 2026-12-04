import os
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[key] = "3"
from round2_joint import *
from dataclasses import dataclass
from math import lcm

# Nonnegative monomial basis 1,d,W,d^2,dW,W^2. The same Bernstein
# coefficients represent one site in every row, including both observables.
box=g.Box
def poly(c=0,d=0,W=0,dd=0,dW=0,WW=0,dWW=0):return [v if isinstance(v,box) else box(v) for v in (c,d,W,dd,dW,WW,dWW)]
def plus(a,b):return [v+w for v,w in zip(a,b)]
def scale(k,a):return [w*k for w in a]
def build_rows(a,low,outside):
    x,y,r,s,mu,q,h,t,L,C,ii,j=[a[n] for n in ("x","y","r","s","mu","q","h","t","L","C","i","j")]
    k=F(1,2)-x;B=T/y.sq();delta=t-h*L;xy=a["xy"]
    zq=poly(q,-1) if low else poly()
    zq2=poly(q.sq(),-2*q,dd=1) if low else poly()
    tail=plus(scale(C,zq),scale(-4*T,zq2))
    dev=poly(-r.sq(),2*r,dd=-1)
    G1=plus(plus(plus(poly(r*a["sig"]),dev),scale(s-8*T*a["p"],zq)),scale(-4*T,zq2))
    JU=poly(mu,-(1-outside))
    J=poly(mu,dW=-1)
    Bw=poly(d=F(1,1)/r if outside else F(-1,1)/r,dW=F(-2,1)/r if outside else F(2,1)/r)
    rows=[poly(-r,d=1),poly(r,d=-1),poly(-L,W=1),poly(L,W=-1),G1,JU,plus(poly(d=-t,dW=h),tail)]
    if a["use_U"]:
        rows.extend([plus(poly(s*outside-mu),scale(-a["f_lo"],JU)),plus(poly(-t*outside,W=h*outside),scale(a["kap_hi"],JU))])
    Harg=poly(((1-L)*delta-h*L.sq())/q,WW=h/q)
    K0=max(F(0),min((mu-a["dmax"]*q).lo,(delta/q).lo))
    tangents_h=[]
    for f in (F(0),F(1,10),F(1,5),F(3,10),F(2,5)):
        th=s.hi*f
        slope=q.lo+B.lo*s.hi/(s.hi-th)**2;off=-B.lo*th**2/(s.hi-th)**2
        rows.append(plus(plus(J,scale(-slope,Harg)),poly(-off)))
        tangents_h.append((slope,off))
    rows.extend(plus(J,poly(-sl*K0-it)) for sl,it in tangents_h)
    rows.append(plus(poly(F(163,500)*q),scale(-1,Harg)))
    if x.lo>=F(2,5):rows.append(plus(poly(2*r*a["sig"]),dev))
    # For each of nine hinges take one linear majorant per entire cell.
    # Since phi(Z)=max(q Z,Z), both expressions are valid necessary rows.
    options=[];expr=[]
    for n in range(9):
        tt=F(n,8)
        zz=poly((1-tt)*(T-j)+tt*(T-ii+j),d=(1-tt)*k*y,W=-tt*k*x)
        budget=poly(F(163,500)*k*k*k/y)
        expr.append(zz)
        options.append([plus(budget,scale(-q,zz)),plus(budget,scale(-1,zz))])
    cc=xy*L
    rows.extend([poly(-4*T,d=y,W=x),poly(-2*T*A/x.sq(),W=(A+2*T)/x,WW=-1),
                 poly(cc-2*T*x),poly(cc+2*(ii-j)-4*T*x),poly(cc+2*j-4*T*y)])
    return rows,options,expr,J,Bw
def hi(poly):return tuple(v.hi for v in poly)
def setup(b,N,floor=True):
    a,why=g.box_params(T,A,b)
    if a is None:return None,[]
    x,y,h=a["x"],a["y"],a["h"];q=a["q"];out=[];branches={}
    for m in range(N):
        dl=a["dmax"].hi*m/N;dh=a["dmax"].hi*(m+1)/N
        for low,da,db in [(True,dl,min(dh,q.hi)),(False,max(dl,q.lo),dh)]:
            if da>db:continue
            d=box(da,db)
            w=box(max(F(0),q.lo-db),max(F(0),q.hi-da)) if low else box(0)
            tail=a["C"]*w-4*T*w.sq()
            for u in range(N):
                wl=max(F(u,N),da/h.hi)
                if floor:wl=max(wl,2*T/x.hi,(4*T-y.hi*db)/x.hi)
                wh=min(F(u+1,N),(A-y.lo*da)/x.lo)
                if da>0:wh=min(wh,(h.hi-a["t"].lo+tail.hi/(da if tail.hi>=0 else db))/h.lo)
                if wl>wh:continue
                outside=int(u<N//2);base=(low,outside)
                if base not in branches:
                    rows,opts,ex,J,Bw=build_rows(a,*base)
                    branches[base]=(list(map(hi,rows)),[[hi(v) for v in pair] for pair in opts],[[float((v.hi+v.lo)/2) for v in p] for p in ex],hi(J),hi(Bw))
                rows,opts,ex,J,Bw=branches[base]
                dm=float((da+db)/2);wm=float((wl+wh)/2)
                bits=tuple(int(p[0]+p[1]*dm+p[2]*wm>=0) for p in ex)
                polys=(rows if floor else rows[:-5])+[opt[idx] for opt,idx in zip(opts,bits)]+[J,Bw,hi(poly(d=1/a["r"],dW=-4/a["r"],dWW=4/a["r"])),hi(poly(d=-1/a["r"],dW=4/a["r"],dWW=-4/a["r"])),hi(poly(WW=1)),hi(poly(WW=-1))]
                coeffs=[(F(1),dval,wval,d2,dval*wval,w2,dval*w2) for dval,d2 in ((da,da*da),((da+db)/2,da*db),(db,db*db)) for wval,w2 in ((wl,wl*wl),((wl+wh)/2,wl*wh),(wh,wh*wh))]
                out.append((base+bits,polys,coeffs,(da,db,wl,wh)))
    return a,out
def numerical(cells):
    mats=[];cache={}
    for tag,poly,coeffs,lims in cells:
        if tag not in cache:cache[tag]=np.asarray(poly,dtype=float).T
        mats.append(np.asarray(coeffs,dtype=float)@cache[tag])
    return np.vstack(mats)
def proof_max(cells,weights,obj):
    best=None;cache={}
    for key,rows,coeffs,_ in cells:
        if key not in cache:
            combined=[sum(v*rows[j][k] for j,v in weights)+(0 if obj is None else rows[obj][k]) for k in range(7)]
            cache[key]=combined
        co=cache[key]
        for point in coeffs:
            value=sum(x*y for x,y in zip(point,co))
            if best is None or value>best:best=value
    return best
def bern(b,N=6):
    a,cells=setup(b,N)
    if not cells:return {"bern_empty":N},{}
    arr=numerical(cells);M=arr[:,:-6]
    sep=lp(np.zeros(len(M)),M,True)
    if not sep.success:raise RuntimeError(sep.message)
    diag={"margin":sep.fun,"N":N}
    if sep.fun<0:
        mult=round_solution(sep);v=proof_max(cells,mult,None)
        if v<0:return {"bern_farkas":N,"mult":mult,"top":v},diag
    lj=lp(arr[:,-6],M,False);lb=lp(arr[:,-5],M,False)
    if lj.success and lb.success:
        diag.update(J=lj.fun,B=lb.fun)
        if floor_gen.verify_jb_cubic_exact(a,tangents,F(float(lj.fun)-1e-8),F(float(lb.fun)-1e-8)):
            mj,mb=round_solution(lj),round_solution(lb)
            J=proof_max(cells,mj,-6);B=proof_max(cells,mb,-5)
            if floor_gen.verify_jb_cubic_exact(a,tangents,J,B):return {"bern_jb":N,"J":J,"B":B,"wJ":mj,"wB":mb},diag
    return None,diag



