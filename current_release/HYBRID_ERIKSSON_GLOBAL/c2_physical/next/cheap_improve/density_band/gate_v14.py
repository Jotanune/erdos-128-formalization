"""Exact projection test. All intervals are closed and all physical energies unordered."""
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[v]="1"
from fractions import Fraction as F
import sys,pathlib,json,math
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parents[1]))
from certify import upper_root
import joint_rows
D=pathlib.Path(__file__).parent
H=F(1,2);I0=F(1,25);x0=F(2,5)
def init_floor(T,I,hi,n=2000):
    """Finite scalar alternative: when sigma<0 use the frozen maximum shift guard, with actual mu and positivity j."""
    failed=[]; tested=0;worst=F(-1)
    K=4*T
    for z in range(n//3,n//2):
        a,b=max(F(1,3),F(z,n)),min(H,F(z+1,n))
        if a>=b: continue
        ylo,yhi=1-b,1-a;ql=(H-b)/yhi;qh=(H-a)/ylo
        C=hi/2
        # The improvement E>=T enforces j≤(I+(h/2-I)q-T)/(1-q²) since q<1.
        en0=3*a*a/2-5*a/4+F(9,32) if a<F(3,8) else a*(H-a)/2
        if a<F(3,8)<=b:en0=max(en0,F(3,8)*F(1,8)/2)
        jh=min(I,I+en0-T,(I+(C-I)*qh-T)/(1-qh*qh))
        # sigma<0 also requires x*j < Ty
        phys_jh=jh
        jh=min(jh,T*yhi/a)
        M=jh/(ylo*ylo)
        low=4*T
        if M<low: continue
        tested+=1
        assert 1+3*K-2*(3+4*K)*M>=0
        # t maximizing the low-branch polynomial can be clipped to the actual q.
        point=min(qh,(K+M)/(1+K))
        # for mu<=M, global max quadratic G is increasing (N'), or use a direct interval clip.
        global_bound=(-(3+4*K)*M*M+(1+3*K)*M-K)/(1+K)
        direct=M-K*(1-point)**2+2*M*point-point*point-(2*low)**2
        # Shift the common affine tangent by u(d-r), which averages to zero.
        ns=b*phys_jh-T*(1-b)
        sh=min(0, ns/(yhi*yhi*(H-a))) if ns<0 else F(0)
        local=min(global_bound,direct)
        if local>=0 and sh<0:
            for u in (F(1,1000),F(1,500),F(1,200),F(1,100),F(1,50),F(3,100)):
                lower=global_bound+u*(K-(1+2*K)*low)/(1+K)+u*u/(4*(1+K))
                higher=sh*ql+u*u/4
                local=min(local,max(lower,higher))
        worst=max(worst,local)
        if local>=0:failed.append([str(a),str(b),str(M)])
    return tested,worst,failed
def calc(T,I,hi,a,b,f,g,il=0,rho_lo=0):
    kl,kh=H-b,H-a;yl,yh=1-b,1-a;ql,qh=kl/yh,kh/yl;pl=1-qh;K=4*T
    near=max(F(0),a-x0,x0-b);far=max(abs(a-x0),abs(b-x0))
    dc=I-I0
    ph=F(3,125)-T+max(dc*a,dc*b)-near**2*(a/2+F(3,20))
    epslo=2*max(F(0),F(3,8)-b)**2; epshi=2*max(F(0),F(3,8)-a)**2
    ph+=b*epshi
    if ph<0:return None
    plow=max(F(0),F(3,125)-T+min(dc*a,dc*b)-far**2*(b/2+F(3,20))+a*epslo)
    lh=g*ph/a;ll=f*plow/b;jl=I+b*kl/2+epslo-T-lh;jh=I+a*kh/2+epshi-T-ll
    jh=min(jh,(I+(hi/2-I)*qh-T)/(1-qh*qh))
    ml=max(4*T,jl/yh**2);mh=jh/yl**2;rl=2*ml;rh=2*mh
    if ml>mh:return None
    sl=(1-g)*plow/(yh*yh*kh);sh=(1-f)*ph/(yl*yl*kl)
    if sh<0:return None
    best=None
    for theta in (F(0),F(1,100),F(1,50),F(1,25),F(1,16),F(1,10)):
        lo,up=0,100
        while up-lo>1:
            gi=(lo+up)//2;cv=F(gi,100);res=1-cv;A=K+res
            B=rl+sl-2*K-2*res*(rh+theta)
            C=K-mh+res*(rl+theta)**2
            point=max(0,min(qh,-B/(2*A)))
            if A*point**2+B*point+C>=0:lo=gi
            else:up=gi
        if lo:
            rate=F(lo,100);budget=(rh*sh+(1-rate)*theta**2)/rate
            best=budget if best is None else min(best,budget)
    if best is None:return dict(gap=-1,stage="variance")
    V=best;m=upper_root(V/(rl*rl+V));m2=upper_root(V)/rl
    rq=rl-qh;eta=(upper_root(rq*rq+V)-rq)/2
    c=H-lh/(b*kl)+epslo/(a*kh);assert c>0 and pl>0
    flo=max(il,I-lh)
    XYlo=a*(1-a);XYhi=b*(1-b)
    L=min((1+m)/2,(hi/2-flo)/XYlo)
    Lmin=max(F(0),(rho_lo/2-I)/XYhi)
    if L<Lmin:return None
    pen=max(F(0), L-c+max(yh/a*(mh-pl*K*(1-qh)),yl/b*(mh-pl*K*(1-qh))))
    dd=rh*(1-2*c)+2*eta*pen/pl
    if dd<0:return None
    de=min(dd,dd*F(373,1000)/(2*yl),((upper_root(V)+upper_root(V+4*rh*dd))/2)**2)
    S=max(F(0),2*rl-12*de/rl)
    bias=min(m, m2*(m2+upper_root(m2*m2+F(16,27)))/2)
    # Positivity of 1-theta gives B<=m*, and |theta_b|<=sqrt(E_tau M²).
    # If all means are bounded by m, then B≤mean(m_b)+(m−mean(m_b))*sqrt(h)-m*h, h=E_tau M².
    # This simultaneous bound is strongest when L falls below 1/2.
    if m>0:
        av=2*L-1
        if av<=m:
            hh=max(F(0),1-2*yl/b*rl+upper_root(V)/(2*rl))
            opt=max(F(0),min(F(1),upper_root(hh),(m-av)/(2*m)))
            bias=min(bias,av+(m-av)*opt-m*opt*opt)
    centre=max(F(0),Lmin-H,H-L)
    vw=F(1,4)-centre**2-yl/b*rl/2
    delta=F(373,1000);assert F(3,2)*delta**2-F(5,4)*delta+F(9,32)<T
    aa=delta/a;ab=delta/b;ratio_lo=yl/b;ratio_hi=yh/a
    vert=min(L,max(Lmin,aa/2))
    vw=min(vw,aa*vert-vert**2-ab*ratio_lo*rl+ratio_hi**2*(rh**2+V))
    if vw<0:return None
    Dlow=max(0,rl*max(0,1-2*L)-2*upper_root(V*vw))
    if dd<Dlow and L<=H:return None
    if Lmin>H and rl*(2*Lmin-1)>2*upper_root(V*vw):return None
    cov_hi=max(rl*(1-2*Lmin),rh*(1-2*Lmin))+2*upper_root(V*vw)
    if cov_hi<0:return None
    dd=min(dd,cov_hi)
    # Degree caps also retain the signed loss D/r in the bias.
    delta=F(373,1000); ratlo=yl/b;rathi=yh/a
    hnu=1+4*max((delta/a-1)*Lmin,(delta/a-1)*L)-4*(delta/b)*ratlo*rl+4*rathi**2*(rh**2+V)
    hh=max(F(0),min(F(1),hnu+upper_root(V)/(2*rl)))
    ht=upper_root(hh)
    loss=1-ht
    gg=max(0,1-ratlo*rl)**2/(4*ratlo)+rathi*upper_root(V)/2
    de=min(dd*delta/(2*yl),rh*dd+upper_root(V*gg*dd),de)
    S=max(F(0),2*rl-12*de/rl)
    av=2*L-1
    if m>0 and av<=m:
        opt=max(F(0),min(ht,(m-av)/(2*m)))
        bias=min(bias,av+(m-av)*opt-m*opt*opt)
    kc=min(b*b,b*delta/2)/(2*rl)+yh*yh/2
    up=kc*dd+XYhi*(1+bias-S)/4
    zb=m2*(m2+upper_root(m2*m2+F(16,27)))/2
    up=min(up,max(F(0),kc-XYlo*loss/(4*rh))*dd+XYhi*(1+zb-S)/4)

    csite=min(1,c)
    for tsite in (qh,max(qh,(qh+rl)/2),max(qh,rl),max(qh,rl-F(1,100)),max(qh,rl+F(1,100))):
        diff=rh-tsite
        above=(diff+upper_root(diff*diff+V))/2
        if dd<rl-2*tsite*L-2*(1-csite)*above:return None
        alpha0=yl/b
        hshort=(upper_root((rl-tsite)**2+V)-(rl-tsite))/2
        law=tsite*L+max((1-csite)*(rh-tsite),(1-csite)*(rl-tsite))
        law+=max(0,1-csite-alpha0*tsite)*hshort+alpha0*(V+max(0,tsite-rl)**2)
        if rl-dd>2*law:return None

    if flo<=up and joint_rows.wins(K,mh,rh+sh,rl,rh,ql,qh,delta/(2*yl),yl/b,delta/a,L,dd):return None
    return dict(gap=flo-up,stage="cost",x=[a,b],f=[f,g],m=m,L=L,V=V,D=dd,E=de,B=bias,S=S,c=c,Imin=flo)
def walk(T,I,hi,maxdepth=22,il=0,rho_lo=0):
    samples={};bad=[];worst=None
    def rec(a,b,f,g,h):
        nonlocal worst
        ans=calc(T,I,hi,a,b,f,g,il=il,rho_lo=rho_lo)
        if ans is None:
            samples["empty"]=samples.get("empty",0)+1;return
        if ans["gap"]>0:
            samples["proved"]=samples.get("proved",0)+1
            if worst is None or ans["gap"]<worst:worst=ans["gap"]
            return
        if h>=maxdepth:
            bad.append(ans);return
        if bad:return
        if b-a>F(1,1000)*(g-f):
            z=(a+b)/2;rec(a,z,f,g,h+1);rec(z,b,f,g,h+1)
        else:
            z=(f+g)/2;rec(a,b,f,z,h+1);rec(a,b,z,g,h+1)
    K=4*T; m=9*I/4
    assert I<2*T and 1+3*K>2*(3+4*K)*m and -(3+4*K)*m*m+(1+3*K)*m-K<0
    assert T>F(3,125)+(I-I0)*F(49,100)-(F(49,100)-x0)**2*(F(49,200)+F(3,20)) and I<=F(2,47) and I+F(1,4)-3*F(49,100)**2/2<0
    rec(F(1,3),F(3,8),F(0),F(1),0)
    rec(F(3,8),F(49,100),F(0),F(1),0)
    return samples,worst,bad
if __name__=="__main__":
    T,I,hi=map(F,sys.argv[1:4]);mode=sys.argv[4]
    if mode=="gate":
        n,v,z=init_floor(T,I,hi);print("sigma",n,float(v),len(z),z[:3])
        for a,f in [(x0,F(0)),(x0,F(1,4)),(x0,F(1,2)),(x0,F(1))]:
            r=calc(T,I,hi,a,a,f,f);print(float(f),None if r is None else {k:float(v) if not isinstance(v,(str,list)) else v for k,v in r.items()})
    else:
        n,w,b=init_floor(T,I,hi,n=18000);s,g,z=walk(T,I,hi)
        out={"T":str(T),"I":str(I),"rho_upper":str(hi),"sigma_exceptions":b,"sigma_max":str(w),"leaves":s,"worst":str(g),"first_failure":z[:1]}
        (D/("density_"+str(T).replace("/","d")+"_"+str(I).replace("/","d")+"_"+str(hi).replace("/","d")+".json")).write_text(json.dumps(out,default=str,indent=2))
        print("sigma",len(b),"leaves",s,"gap",None if g is None else float(g),"failure",z[:1])











