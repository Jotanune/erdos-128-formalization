from pathlib import Path
import math,json,os
for k in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS'):os.environ[k]='1'
from fractions import Fraction as F
import ast,itertools
h=Path(__file__).resolve().parent
# Load only the graph constructors, bypassing precomputed outputs and checks.
code=(h/'global_bridge_checks.py').read_text(encoding='utf-8-sig')
f=next(a for a in ast.parse(code).body if isinstance(a,ast.FunctionDef) and a.name=='witnesses')
pool=dict(itertools=itertools);exec(compile(ast.Module(body=[f],type_ignores=[]),'graphs','exec'),pool)
def test(n,raw,w,X):
 Y=[i for i in range(n) if i not in X];X=list(X);x=sum(w[i] for i in X);y=sum(w[j] for j in Y)
 Adj=lambda i,j:int((i,j) in raw or (j,i) in raw)
 E=lambda f,XX,YY:sum(w[i]*w[j]*f(i,j) for i in XX for j in YY)
 assert all(not(Adj(i,j)*Adj(j,k)*Adj(k,i)) for i,j,k in itertools.product(range(n),repeat=3))
 mass=sum(w);short=x*y;xx=x/mass; yy=y/mass; assert x and y
 signs=lambda i,j:2*Adj(i,j)-1
 d={j:sum(w[v]*Adj(j,v) for v in Y)/y for j in Y}
 r=sum(w[j]*d[j] for j in Y)/y
 if r==0:return None
 eps=sum(w[j]*abs(d[j]-r) for j in Y)/y
 mb={a:sum(w[j]*signs(a,j) for j in Y)/y for a in X}
 hmean=sum(w[a]*abs(mb[a]) for a in X)/x
 corr={(i,j):sum(w[a]*signs(a,i)*signs(a,j) for a in X)/x for i in Y for j in Y}
 corr2=E(lambda i,j:corr[i,j]**2,Y,Y)/y**2
 edef=E(lambda i,j:Adj(i,j)*(1+corr[i,j])/2,Y,Y)/y**2
 normlow=2*r-4*edef-(8*edef+eps)/r
 assert hmean<=(edef+2*eps)/r and corr2>=normlow
 U=E(Adj,X,X)/2;J=E(Adj,Y,Y)/2;C=E(Adj,X,Y)
 mean=[F(0)]*3
 for b in X:
  for v in Y:
   colors={i:-signs(i,v)*signs(b,v) for i in X}|{j:signs(b,j) for j in Y}
   mono=lambda i,j:Adj(i,j)*int(colors[i]==colors[j])
   p=w[b]*w[v]/short
   for k,(A,B,den) in enumerate(((X,X,2),(Y,Y,2),(X,Y,1))):
    mean[k]+=p*E(mono,A,B)/(den*mass**2)
 bound=(xx**2*hmean/2,yy**2*edef/2,xx*yy*(1+2*hmean-corr2)/4)
 assert all(actual<=top for actual,top in zip(mean,bound)) and mean[1]==bound[1]
 # The third-moment in the exact cross identity is small by hmean.
 T=E(lambda b,j:mb[b]*signs(b,j)*sum(w[i]*signs(i,j) for i in X)/x,X,Y)/short
 meanf=2*C/short-1
 assert mean[2]==xx*yy*(1+meanf-T-corr2)/4 and abs(T)<=hmean and abs(meanf)<=hmean
 return dict(actual=mean,bounds=bound,r=r,e=edef,h=hmean,degree_spread=eps,corr2=corr2,correlation_floor=normlow)
out=[]
for name,(n,raw) in pool['witnesses']().items():
 for wtype,weights in [('uniform',[1]*n),('skew',[1+(3*i)%7 for i in range(n)]),('boundary',[i%4 for i in range(n)])]:
  w=list(map(F,weights))
  for j,X in enumerate(([i for i in range(n) if i%2==0],list(range(1,n//2+1)),[0,1],[n-2,n-1])):
   info=test(n,raw,w,X)
   if info is not None:out.append(dict(graph=name,weights=wtype,cut=j,**info))
assert len(out)>50
(h/'two_root_witnesses.json').write_text(json.dumps(out,default=str,indent=2))
print('all two-site cuts, moments, density and price tests verified on',len(out),'weighted oriented cuts')

