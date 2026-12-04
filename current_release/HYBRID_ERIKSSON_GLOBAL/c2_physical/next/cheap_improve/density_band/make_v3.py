from pathlib import Path
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
d=Path(__file__).parent
s=(d/"gate_v2.py").read_text()
a=s.index("    cv=None\n");b=s.index(";m=upper_root",a)
s=s[:a]+'''    best=None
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
    V=best'''+s[b:]
(d/"gate_v3.py").write_text(s)
s=(d/"check_v2.py").read_text();a=s.index("    for z in range(99,0,-1):");b=s.index(";m=sqrtup",a)
s=s[:a]+'''    V=None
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
    if V is None:return False'''+s[b:]
s=s.replace('if V is None:return False;m=sqrtup','if V is None:return False\n    m=sqrtup')
(d/"check_v3.py").write_text(s)
s=(d/"scan_v2.py").read_text().replace("import gate_v2 as g","import gate_v3 as g")
(d/"scan_v3.py").write_text(s)
s=(d/"verify_v2.py").read_text().replace("gate_v2","gate_v3").replace("check_v2","check_v3").replace("verify_v2","verify_v3").replace("v2_bound","v3_bound")
(d/"verify_v3.py").write_text(s)

