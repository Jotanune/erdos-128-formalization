from pathlib import Path
here=Path(__file__).parent
def create(src,out,changes):
    t=(here/src).read_text(encoding="utf-8-sig")
    for a,b in changes:
        assert a in t,a
        t=t.replace(a,b)
    (here/out).write_text(t,encoding="utf-8")
create('gate_v9.py','gate_v10.py',[
 ('    if ph<0:return None','    epslo=2*max(F(0),F(3,8)-b)**2; epshi=2*max(F(0),F(3,8)-a)**2\n    ph+=b*epshi\n    if ph<0:return None'),
 ('-far**2*(b/2+F(3,20)))','-far**2*(b/2+F(3,20))+a*epslo)'),
 ('jl=I+b*kl/2-T-lh;jh=I+a*kh/2-T-ll','jl=I+b*kl/2+epslo-T-lh;jh=I+a*kh/2+epshi-T-ll'),
 ('c=H-lh/(b*kl)','c=H-lh/(b*kl)+epslo/(a*kh)'),
 ('    assert dd>=0','    if dd<0:return None'),
 ('    assert max(x*(I+3*x*x/2-5*x/4+F(9,32)) for x in [F(1,3),F(3,8)])<T','    K=4*T; m=9*I/4\n    assert I<2*T and 1+3*K>2*(3+4*K)*m and -(3+4*K)*m*m+(1+3*K)*m-K<0'),
 (' and I<=I0',' and I<=F(2,47) and I+F(1,4)-3*F(49,100)**2/2<0'),
 ('    rec(F(3,8),F(49,100)','    rec(F(1,3),F(3,8),F(0),F(1),0)\n    rec(F(3,8),F(49,100)')])
create('check_v9.py','check_v10.py',[
 ('    if ph.b<0:return None','    extra=2*Intv(max(Q(0),Q(3,8)-X.b),max(Q(0),Q(3,8)-X.a)).sq()\n    ph=ph+X*extra\n    if ph.b<0:return None'),
 ('en=(X*k/2)','en=(X*k/2)+extra'),
 ('rate=H-lam/(X*k)','rate=H+(extra-lam)/(X*k)'),
 ('    assert D>=0','    if D<0:return None'),
 ('    from sign_verify_v9 import sign_second','    from sign_verify_v9 import sign_second\n    K=4*T; M=I*Q(9,4)\n    assert I<2*T and 1+3*K-2*(3+4*K)*M>0 and M*(1+3*K-(3+4*K)*M)<K\n    assert I<=Q(2,47) and I+Q(1,4)<3*Q(49,100)**2/2'),
 ('    count=[0,0,0];worst=1','    todo.append((Intv(Q(1,3),Q(3,8)),Intv(0,1),0))\n    count=[0,0,0];worst=1')])
create('verify_v9.py','verify_v10.py',[('check_v9','check_v10'),('gate_v9','gate_v10'),('verify_v9','verify_v10'),('sign_verify_v10','sign_verify_v9'),('v9_bound','v10_bound'),('il<I<=Q(1,25)','il<I<=Q(2,47)')])
create('scan_v9.py','scan_v10.py',[('gate_v9','gate_v10'),('range(300)','range(480)'),('x=.375+.055*ix/300','x=1/3+.12*ix/480')])

