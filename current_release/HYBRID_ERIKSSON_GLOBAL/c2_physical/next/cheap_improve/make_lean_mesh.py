"""Produce rational box certificates matching the Lean geometry and arithmetic, with explicit outward rounding."""
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
import math,json
from pathlib import Path
from independent import Intv,iv,sqrtup,Q
here=Path(__file__).parent
T=Q(2397,100000);I=Q(1,25);K=4*T;M=Q(203,2000);H=Q(1,2)
den=10**9
def upper(x):return Q(math.ceil(x*den),den)
def lower(x):return Q(math.floor(x*den),den)
def search(x,f):
    y=1-x;k=H-x;q=k/y;p=1-q
    raw=iv(Q(3,125)-T)-(x-Q(2,5)).sq()*(x*H+Q(3,20))
    if raw.b<0:return "empty",None
    ph=Intv(max(0,raw.a),raw.b)
    loss=f*ph/x;mu=(I+x*k*H-T-loss)/y.sq()
    if max(mu.a,K)>min(mu.b,M):raise ValueError("outside mu but current Lean empty rule only handles phi")
    mu=Intv(max(mu.a,K),min(mu.b,M));r=2*mu
    s=(1-f)*ph/(y.sq()*k);c=H-loss/(x*k)
    for i in range(99,0,-1):
        g=Q(i,100);A=K+1-g
        b=(r+s-2*K-2*(1-g)*r).a;C=(K-mu+(1-g)*r.sq()).a
        if (b>=0 and C>=0) or (2*A*q.b+b<=0 and A*q.b*q.b+b*q.b+C>=0) or b*b<=4*A*C:break
    else:return "split",None
    v=upper((r*s).b/g)
    m=upper(sqrtup(v/(r.a*r.a+v)))
    rk=r.a-q.b
    if rk<0:return "split",None
    eta=upper((sqrtup(rk*rk+v)-rk)/2)
    assert 0<g<=1 and g*v>=(r*s).b and 0<=m<=1 and (r.a*r.a+v)*m*m>=v
    assert 4*eta*(eta+r.a-q.b)>=v
    P=max(0,((iv((1+m)/2)-c)+(y/x)*(mu-p*K*p)).b)
    D=upper((r*(1-2*c)+(iv(2*eta*P)/p)).b)
    if D<0:return "split",None
    E=min(D,upper(((sqrtup(v)+sqrtup(v+4*r.b*D))/2)**2))
    assert D<=E or (r.b*D<=E and v<=2*(E-r.b*D) and v*E<=(E-r.b*D)**2)
    zz=v/(r.a*r.a)
    N=upper(((sqrtup(zz)+sqrtup(zz+Q(16,27)))/2)**2)
    B=min(m,upper(sqrtup(v*N)/r.a))
    assert B>=m or (N>=Q(4,27) and zz<=2*(N-Q(4,27)) and zz*N<=(N-Q(4,27))**2 and v*N<=(r.a*B)**2)
    S=max(Q(0),lower(2*r.a-12*E/r.a))
    new=x.sq()*(iv(D)/r)*H + y.sq()*D*H+x*y*(1+B-S)/4
    if new.b>=I-loss.b:return "split",None
    return "win",[g,v,m,eta,D,E,N,B,S]
def bit(a): return str(a) if '/' not in str(a) else '('+str(a)+')'
def bo(x,f):return '(⟨⟨'+bit(x.a)+','+bit(x.b)+'⟩,⟨'+bit(f.a)+','+bit(f.b)+'⟩⟩:Box)'
def zdef(i,x,f,c):
    name='leaf'+str(i)
    box=bo(x,f)
    if c is None:
        return 'theorem '+name+' : '+box+'.closed := Box.empty _ (by decide +kernel)'
    cc='(⟨'+','.join(bit(z) for z in c)+'⟩:cert)'
    return 'theorem '+name+' : '+box+'.closed := Box.certified _ '+cc+' (by decide +kernel)'
def recurse(x,f,leaves,depth=0):
    mode,c=search(x,f)
    if mode!="split":
        i=len(leaves);leaves.append((x,f,c));return ["leaf",i]
    assert depth<35,(x,f)
    if x.b-x.a>Q(1,1750)*(f.b-f.a):
        z=(x.a+x.b)/2
        return ["X",str(z),recurse(Intv(x.a,z),f,leaves,depth+1),recurse(Intv(z,x.b),f,leaves,depth+1)]
    z=(f.a+f.b)/2
    return ["F",str(z),recurse(x,Intv(f.a,z),leaves,depth+1),recurse(x,Intv(z,f.b),leaves,depth+1)]
def pack(prefix,proofs):
    return prefix+'\nnamespace CheapDiscount.Mesh.Computed\nopen CheapDiscount.Mesh\nset_option maxRecDepth 20000\nset_option maxHeartbeats 0\n'+ '\n'.join(proofs)+'\nend CheapDiscount.Mesh.Computed\n'
if __name__=="__main__":
    leaves=[];tree=recurse(Intv(Q(39,100),Q(41,100)),Intv(0,1),leaves)
    print("cells",len(leaves))
    outgoing={"leaves":[{"x":[str(x.a),str(x.b)],"f":[str(f.a),str(f.b)],"witness":list(map(str,c)) if c else None} for x,f,c in leaves],"tree":tree}
    (here/"lean_mesh_data.json").write_text(json.dumps(outgoing,indent=2))
    proof=[zdef(i,*a) for i,a in enumerate(leaves)]
    select=next(i for i,(_,_,v) in enumerate(leaves) if v)
    (here/"CheapMeshPilot.lean").write_text(pack("import CheapMeshVerify",[proof[select],"#print axioms leaf"+str(select)]),encoding="utf-8")


