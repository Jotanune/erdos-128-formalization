from pathlib import Path
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
d=Path(__file__).parent
s=(d/"sign_verify_v5.py").read_text()
s=s.replace("todo=[(Intv(K,M),0)]","todo=[(X,Intv(K,M),0)]").replace("U,depth=todo.pop();key=test(T,I,lo,hi,il,X,U)","Z,U,depth=todo.pop();key=test(T,I,lo,hi,il,Z,U)")
s=s.replace("if depth==15:raise ValueError((X,U))\n            z=(U.a+U.b)/2;todo.extend([(Intv(U.a,z),depth+1),(Intv(z,U.b),depth+1)])",'''if depth==30:raise ValueError((Z,U))
            if 5*(Z.b-Z.a)>U.b-U.a:
                z=(Z.a+Z.b)/2;todo.extend([(Intv(Z.a,z),U,depth+1),(Intv(z,Z.b),U,depth+1)])
            else:
                z=(U.a+U.b)/2;todo.extend([(Z,Intv(U.a,z),depth+1),(Z,Intv(z,U.b),depth+1)])''')
(d/"sign_verify_v8.py").write_text(s)
s=(d/"sign_budget_v5.py").read_text()
s=s.replace("todo=[(4*T,m,0)]","todo=[(a,b,4*T,m,0)]").replace("l,u,n=todo.pop();key=sign_region(T,I,lo,hi,il,a,b,l,u)","a1,b1,l,u,n=todo.pop();key=sign_region(T,I,lo,hi,il,a1,b1,l,u)")
s=s.replace('if n==14:raise ValueError(("negative sigma unresolved",a,b,l,u))\n            mid=(l+u)/2;todo.extend([(l,mid,n+1),(mid,u,n+1)])','''if n==30:raise ValueError(("negative sigma unresolved",a1,b1,l,u))
            if 7*(b1-a1)>u-l:
                z=(a1+b1)/2;todo.extend([(a1,z,l,u,n+1),(z,b1,l,u,n+1)])
            else:
                mid=(l+u)/2;todo.extend([(a1,b1,l,mid,n+1),(a1,b1,mid,u,n+1)])''')
(d/"sign_budget_v8.py").write_text(s)
s=(d/"check_v7.py").read_text().replace("from sign_verify_v5 import","from sign_verify_v8 import")
(d/"check_v8.py").write_text(s)
s=(d/"verify_v7.py").read_text().replace('check_v7 as check','check_v8 as check').replace('from sign_budget_v5 import','from sign_budget_v8 import').replace('v7_bound','v8_bound').replace('here/"check_v7.py"','here/"check_v8.py"').replace('here/"sign_budget_v5.py",here/"sign_verify_v5.py"','here/"sign_budget_v8.py",here/"sign_verify_v8.py"').replace('here/"verify_v7.py"','here/"verify_v8.py"')
(d/"verify_v8.py").write_text(s)

