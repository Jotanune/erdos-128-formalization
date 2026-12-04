import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
from pathlib import Path
p=Path(__file__).parent
s=(p/"gate_v3.py").read_text()
s=s.replace("    if vw<0:return None",'''    delta=F(373,1000);assert F(3,2)*delta**2-F(5,4)*delta+F(9,32)<T
    aa=delta/a;ab=delta/b;ratio_lo=yl/b;ratio_hi=yh/a
    vert=min(L,max(Lmin,aa/2))
    vw=min(vw,aa*vert-vert**2-ab*ratio_lo*rl+ratio_hi**2*(rh**2+V))
    if vw<0:return None''')
s=s.replace("up=b*b*dd/(2*rl)","up=min(b*b,b*delta/2)*dd/(2*rl)")
(p/"gate_v5.py").write_text(s)
s=(p/"check_v4.py").read_text()
s=s.replace("    if vw<0 or (L<H",'''    delta=Q(373,1000);assert 3*delta*delta/2-5*delta/4+Q(9,32)<T
    deltaX=iv(delta)/X;rat=Y/X
    # deltaX*L - L² = deltaX²/4 - (L-deltaX/2)².
    vextra=(deltaX.sq()/4-(Intv(lmin,L)-deltaX/2).sq()-deltaX*rat*r+rat.sq()*(r.sq()+V)).b
    vw=min(vw,vextra)
    if vw<0 or (L<H''').replace("upper=X.b**2*D/(2*r.a)","upper=min(X.b**2,X.b*delta/2)*D/(2*r.a)")
s=s.replace("from sign_verify import sign_second","from sign_verify_v5 import sign_second")
(p/"check_v5.py").write_text(s)
s=(p/"sign_budget.py").read_text()
s=s.replace("    if vw<0:return","""    delta=Q(373,1000);aa=delta/a;vert=min(L,max(L0,aa/2))
    vw=min(vw,aa*vert-vert**2-(delta/b)*(y/b)*rl+(z/a)**2*(rh**2+best))
    if vw<0:return""")
(p/"sign_budget_v5.py").write_text(s)
s=(p/"sign_verify.py").read_text()
s=s.replace('    if vd<0:return', '''    ux=iv(Q(373,1000))/X;rat=Y/X
    vd=min(vd,(ux.sq()/4-(Intv(lmin,lmax)-ux/2).sq()-ux*rat*r+rat.sq()*(r.sq()+V)).b)
    if vd<0:return''')
(p/"sign_verify_v5.py").write_text(s)
s=(p/"verify_v4.py").read_text().replace("import gate_v3 as gate, check_v4 as check","import gate_v5 as gate, check_v5 as check").replace("from sign_budget import","from sign_budget_v5 import").replace("v4_bound","v5_bound").replace('here/"check_v4.py",here/"sign_budget.py",here/"sign_verify.py"','here/"check_v5.py",here/"gate_v5.py",here/"sign_budget_v5.py",here/"sign_verify_v5.py"').replace('here/"verify_v4.py"','here/"verify_v5.py"')
(p/"verify_v5.py").write_text(s)
s=(p/"scan_v3.py").read_text().replace("import gate_v3 as g","import gate_v5 as g")
(p/"scan_v5.py").write_text(s)

