from pathlib import Path
here=Path(__file__).parent
def create(src,out,changes):
    t=(here/src).read_text(encoding="utf-8-sig")
    for a,b in changes:
        assert a in t,a
        t=t.replace(a,b)
    (here/out).write_text(t,encoding="utf-8")
fst="""    # Degree caps also retain the signed loss D/r in the bias.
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
"""
snd="""    hnu=(1+4*(deltaX-1)*Intv(lmin,L)-4*deltaX*rat*r+4*rat.sq()*(r.sq()+V)).b
    hcap=max(Q(0),min(Q(1),hnu+sqrtup(V)/(2*r.a)))
    hroot=sqrtup(hcap)
    charge=max(0,1-(rat*r).a)**2/(4*rat.a)+rat.b*sqrtup(V)/2
    E=min(E,r.b*D+sqrtup(V*charge*D))
    S=max(0,2*r.a-12*E/r.a)
    if a<=m and m>0:
        u=max(0,min(hroot,(m-a)/(2*m)));B=min(B,a+(m-a)*u-m*u*u)
    coeff=min(X.b**2,X.b*delta/2)/(2*r.a)+Y.b**2/2
    upper=coeff*D+XY.b*(1+B-S)/4
    zupper=z*(z+sqrtup(z*z+Q(16,27)))/2
    upper=min(upper,max(0,coeff-XY.a*(1-hroot)/(4*r.b))*D+XY.b*(1+zupper-S)/4)
"""
create('gate_v7.py','gate_v9.py',[('    up=min(b*b,b*delta/2)*dd/(2*rl)+yh*yh*dd/2+XYhi*(1+bias-S)/4',fst)])
create('check_v8.py','check_v9.py',[('from sign_verify_v8 import sign_second','from sign_verify_v9 import sign_second'),('    upper=min(X.b**2,X.b*delta/2)*D/(2*r.a)+Y.b**2*D/2+XY.b*(1+B-S)/4',snd)])
sf="""    if joint_rows.wins(K,mh,rh+eu,rl,rh,q0,qt,delta/(2*y),y/b,delta/a,L,dd):return "site"
    E=delta*dd/(2*y);S=max(0,2*rl-12*E/rl)
    tau=upper_root(best)/rl
    B=min(m,tau*(tau+upper_root(tau*tau+Q(16,27)))/2)
    if m>0 and 2*L-1<=m:
        a0=2*L-1; t0=min(Q(1),max(Q(0),(m-a0)/(2*m)))
        B=min(B,a0+(m-a0)*t0-m*t0*t0)
    cost=b*delta*dd/(4*rl)+z*z*dd/2+b*(1-b)*(1+B-S)/4
    if a>=Q(3,8):env=a*kh/2
    else:env=max(3*a*a/2-5*a/4+Q(9,32),3*b*b/2-5*b/4+Q(9,32),a*kh/2)
    if cost<max(il,T+jl-env):return "two_roots"
    return None

def sign_first"""
ss="""
    if joint_check.rejects(K,U,S,r,q,Y,X,lmax,D,Q(373,1000)):return "site"
    E=D*Q(373,1000)/(2*Y.a)
    sr=max(0,2*r.a-12*E/r.a)
    z=sqrtup(V)/r.a
    bv=min(sqrtup(V/(r.a*r.a+V)),z*(z+sqrtup(z*z+Q(16,27)))/2)
    m=sqrtup(V/(r.a*r.a+V));a0=2*lmax-1
    if m>0 and a0<=m:
        qq=(m-a0)/(2*m)
        bv=min(bv,a0+(m-a0)*min(1,qq)-m*min(1,qq)**2)
    cap=X.b*Q(373,1000)*D/(4*r.a)+Y.b**2*D/2+(X*Y).b*(1+bv-sr)/4
    if X.a>=Q(3,8):env=(X*k/2).b
    else:env=max((3*X.sq()/2-5*X/4+Q(9,32)).b,(X*k/2).b)
    if cap<max(il,T+j.a-env):return "two_roots"

def sign_second"""
create('sign_budget_v8.py','sign_budget_v9.py',[('import gate_v3','import joint_rows\nimport gate_v3'),('    return None\n\ndef sign_first',sf)])
create('sign_verify_v8.py','sign_verify_v9.py',[('import check_v3','import joint_check\nimport check_v3'),('\ndef sign_second',ss)])
create('verify_v8.py','verify_v9.py',[('gate_v7','gate_v9'),('check_v8','check_v9'),('sign_budget_v8','sign_budget_v9'),('sign_verify_v8','sign_verify_v9'),('verify_v8','verify_v9'),('v8_bound','v9_bound')])
create('scan_v7.py','scan_v9.py',[('gate_v7','gate_v9')])

