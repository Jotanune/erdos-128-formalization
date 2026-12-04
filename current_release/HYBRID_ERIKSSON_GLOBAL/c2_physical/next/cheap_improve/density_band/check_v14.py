"""Independent exact interval verification for the restricted-density inexpensive cut."""
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[v]="1"
import json,sys
from fractions import Fraction as Q
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import joint_check
from independent import Intv,iv,sqrtup
here=Path(__file__).parent
H=Q(1,2);I0=Q(1,25)
def preliminary(T,I,hi):
    K=4*T
    assert T>9*I/16 and T>I/2 and I<=I0
    assert max(x*(I+3*x*x/2-5*x/4+Q(9,32)) for x in (Q(1,3),Q(3,8)))<T
    # For sigma<0 the maximum of e-d²+r(d-r) in the high branch is strictly negative unless d=0
    # (where it is -r²). On troublesome intervals certify both branches after an affine shift.
    data=[0,0,0]; N=16000
    for j in range(N//3,N//2):
        a,b=max(Q(1,3),Q(j,N)),Q(j+1,N)
        if a>=b:continue
        X=Intv(a,b);Y=1-X;k=H-X;P=k/Y
        env=max([x*(H-x)/2 if x>=Q(3,8) else 3*x*x/2-5*x/4+Q(9,32) for x in [a,b]])
        jmax=min(I,I+env-T,(I+(hi/2-I)*P.b-T)/(1-P.b**2))
        mmax=min(jmax/(Y.a**2), T/(X.a*Y.a))
        if mmax<4*T:continue
        assert (1+3*K)-2*(3+4*K)*mmax>0
        gap=((1+3*K)*mmax-K-(3+4*K)*mmax**2)/(1+K)
        if gap<0:data[0]+=1;continue
        sn=X.b*jmax-T*Y.a
        assert sn<0
        sup=sn/(Y.b**2*k.b)
        for t in (Q(1,500),Q(1,250),Q(1,100),Q(1,50)):
            low=gap+t*(K-(1+2*K)*(4*T))/(1+K)+t*t/(4*(1+K))
            high=P.a*sup+t*t/4
            if max(low,high)<0:break
        else:raise ValueError((a,b,mmax,sup,gap))
        data[1]+=1
    return data
def bounds(T,I,hi,X,F,il=0,rho_lo=0):
    Y=1-X;k=H-X;q=k/Y;p=1-q;K=4*T
    ph=iv(Q(3,125)-T)+(I-I0)*X-(X-Q(2,5)).sq()*(X/2+Q(3,20))
    extra=2*Intv(max(Q(0),Q(3,8)-X.b),max(Q(0),Q(3,8)-X.a)).sq()
    ph=ph+X*extra
    if ph.b<0:return None
    ph=Intv(max(0,ph.a),ph.b);lam=F*ph/X;en=(X*k/2)+extra
    jj=I+en-T-lam
    prop=(I+(hi/2-I)*q-T)/(1-q.sq())
    if jj.a>prop.b:return None
    jl=Intv(jj.a,min(jj.b,prop.b))/Y.sq()
    if jl.b<4*T:return None
    mu=Intv(max(4*T,jl.a),jl.b);r=2*mu;sig=(1-F)*ph/(Y.sq()*k)
    rate=H+(extra-lam)/(X*k)
    dmax=q.b
    V=None
    for theta in (Q(0),Q(1,80),Q(1,40),Q(1,20),Q(1,10)):
        lo,hi_index=0,100
        while lo+1<hi_index:
            index=(hi_index+lo)//2;cv=Q(index,100);h=1-cv;A=K+h
            P=(r+sig-2*K-2*h*(r+theta)).a
            C=(K-mu+h*(r+theta).sq()).a
            if (P>=0 and C>=0) or (2*A*dmax+P<=0 and A*dmax**2+P*dmax+C>=0) or P**2<=4*A*C:
                lo=index
            else:hi_index=index
        if lo:
            cv=Q(lo,100);bnd=((r*sig).b+(1-cv)*theta*theta)/cv
            V=bnd if V is None else min(V,bnd)
    if V is None:return False
    m=sqrtup(V/(r.a*r.a+V))
    hlow=r.a-q.b;eta=(sqrtup(hlow**2+V)-hlow)/2
    i0=max(il,I-lam.b)
    XY=X*Y
    L=min((1+m)/2,(hi/2-i0)/XY.a)
    lmin=max(Q(0),(rho_lo/2-I)/XY.b)
    if L<lmin:return None
    A=max(0,L-rate.a+((Y/X)*(mu-p*K*(1-q))).b)
    D=(r*(1-2*rate)).b+2*eta*A/p.a
    if D<0:return None
    vw=Q(1,4)-max(0,lmin-H,H-L)**2-(Y/X).a*r.a/2
    delta=Q(373,1000);assert 3*delta*delta/2-5*delta/4+Q(9,32)<T
    deltaX=iv(delta)/X;rat=Y/X
    # deltaX*L - L� = deltaX�/4 - (L-deltaX/2)�.
    vextra=(deltaX.sq()/4-(Intv(lmin,L)-deltaX/2).sq()-deltaX*rat*r+rat.sq()*(r.sq()+V)).b
    vw=min(vw,vextra)
    if vw<0 or (L<H and r.a*(1-2*L)-2*sqrtup(V*vw)>D):return None
    if lmin>H and r.a*(2*lmin-1)>2*sqrtup(V*vw):return None
    D=min(D,(r*(1-2*lmin)).b+2*sqrtup(V*vw))
    if D<0:return None
    E=min(D,D*delta/(2*Y.a),(sqrtup(V)+sqrtup(V+4*r.b*D))**2/4)
    S=max(0,2*r.a-12*E/r.a)
    z=sqrtup(V)/r.a
    B=min(m,z*(z+sqrtup(z*z+Q(16,27)))/2)
    a=2*L-1
    if a<=m:
        # Maximum of a + (m-a)u - m u² on [0,1].
        if m==0:B=min(B,max(0,a))
        else:
            hc=max(Q(0),1-2*(Y/X).a*r.a+sqrtup(V)/(2*r.a))
            u=max(Q(0),min(Q(1),sqrtup(hc),(m-a)/(2*m)));B=min(B,a+(m-a)*u-m*u*u)
    hnu=(1+4*(deltaX-1)*Intv(lmin,L)-4*deltaX*rat*r+4*rat.sq()*(r.sq()+V)).b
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

    for h in (q.b,max(q.b,(q.b+r.a)/2),max(q.b,r.a),max(q.b,r.a-Q(1,100)),max(q.b,r.a+Q(1,100))):
        bar=r.b-h;st=bar+sqrtup(bar**2+V)
        if r.a-D>2*h*L+max(0,1-rate.a)*st:return None
        ratlo=(Y/X).a
        lower=r.a-h
        neg=(sqrtup(lower**2+V)-lower)/2
        coef=max(0,1-rate.a)
        addition=max(0,coef-ratlo*h)*neg+ratlo*(V+max(0,h-r.a)**2)
        law=h*L+coef*(r.b-h)+addition
        if r.a-D>2*law:return None

    if i0<=upper and joint_check.rejects(K,mu,r+sig,r,q,Y,X,L,D,delta):return None
    return i0-upper
def replay(T,I,hi,il=0,rho_lo=0):
    from sign_verify_v14 import sign_second
    K=4*T; M=I*Q(9,4)
    assert I<2*T and 1+3*K-2*(3+4*K)*M>0 and M*(1+3*K-(3+4*K)*M)<K
    assert I<=Q(2,47) and I+Q(1,4)<3*Q(49,100)**2/2
    pre=sign_second(T,I,rho_lo,hi,il)
    assert Q(3,125)-T+(I-I0)*Q(49,100)-(Q(49,100)-Q(2,5))**2*(Q(49,200)+Q(3,20))<0
    todo=[(Intv(Q(3,8),Q(49,100)),Intv(0,1),0)]
    todo.append((Intv(Q(1,3),Q(3,8)),Intv(0,1),0))
    count=[0,0,0];worst=1
    while todo:
        X,F,d=todo.pop();value=bounds(T,I,hi,X,F,il=il,rho_lo=rho_lo)
        if value is None:count[0]+=1;continue
        if value is not False and value>0:
            count[1]+=1;count[2]=max(count[2],d);worst=min(worst,value);continue
        if d>=24:raise ValueError((X,F,d,value))
        # Alternate decision by a local aspect ratio different from the first checker.
        if (X.b-X.a)*1750>F.b-F.a:
            k=(X.a+X.b)/2;todo.extend((z,F,d+1) for z in [Intv(X.a,k),Intv(k,X.b)])
        else:
            k=(F.a+F.b)/2;todo.extend((X,z,d+1) for z in [Intv(F.a,k),Intv(k,F.b)])
    return {"T":str(T),"cut_cap":str(I),"rho_ceiling":str(hi),"sigma_pure_and_tilted":pre,"empty":count[0],"verified":count[1],"depth":count[2],"minimum":str(worst)}
if __name__=="__main__":
    T,I,hi=map(Q,sys.argv[1:4]);rep=replay(T,I,hi)
    f="recheck_"+"_".join(str(z).replace("/","d") for z in (T,I,hi))+".json"
    (here/f).write_text(json.dumps(rep,indent=2))
    print(rep["empty"],rep["verified"],rep["depth"],float(Q(rep["minimum"])))








