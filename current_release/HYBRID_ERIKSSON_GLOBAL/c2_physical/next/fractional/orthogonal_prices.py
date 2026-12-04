"""Two orthogonal iid cuts offered by a rooted 2K2. Each factor is a valid physical two-site polynomial."""
from audit_fraction import *
import numpy as np
from itertools import product,combinations,permutations
from fractions import Fraction as Q
import pickle,gzip
def table():
    path=D/"orth_match_tail.npz"
    if path.exists():return np.load(path)["count"]
    types=gen_tf_graphs_up_to(8);h=next(i for i,A in enumerate(types[4][1]) if all(sum(r)==1 for r in A))
    ref=types[4][1][h];ms=masklist(ref);assert len(ms)==9;look=np.full(16,-1,dtype=np.int16);look[ms]=range(9);kc=key(ref,range(4))
    ps=np.asarray(list(permutations(range(8))),dtype=np.int16).T
    ct=np.zeros((410,162,162),dtype=np.int16)
    for col,G in enumerate(types[8][1]):
        A=np.array(G,dtype=np.int16)
        mask=sum(A[ps[i],ps[j]]<<k for k,(i,j) in enumerate(combinations(range(4),2)))
        q=ps[:,mask==kc];ms0=[look[sum(A[q[i],q[j]]<<i for i in range(4))] for j in range(4,8)]
        t1=81*A[q[4],q[5]]+9*ms0[0]+ms0[1];t2=81*A[q[6],q[7]]+9*ms0[2]+ms0[3]
        p=np.bincount((t1.astype(int)*162+t2),minlength=162**2);assert p.max()<32768;ct[col]=p.reshape(162,162)
    np.savez_compressed(path,count=ct);return ct
def physical(b,L,U,ell,a):
    # Upper bound (P-4b)|s|-a*s*P by (H-4b+|a|*range/2)|s|-a*mid*s.
    H=U;m=(L+U)/2;r=H-4*b+abs(a)*(H-L)/2;assert r>=0
    return (r*ell/2-2*b,r/(2*ell)-2*b,-a*m)
def sitefeature(v,a,ell,b,L,H):
    c,C,m=physical(b,L,H,ell,a)
    return [c+C*x*y+m*(x+y)/2+e*(1+x*y+a*(x+y))/4 for e in [0,1] for x in v for y in v]
def getpolicies():
    g=gen_tf_graphs_up_to(4);A=next(A for A in g[4][1] if all(sum(r)==1 for r in A));edges=[(i,j) for i,j in combinations(range(4),2) if A[i][j]];ms=masklist(A)
    vpos=[i for i,m in enumerate(ms) if m.bit_count()<2]
    two=[(i,m) for i,m in enumerate(ms) if m.bit_count()==2];fixed={}
    for i,m in two:
        sign1=1 if (m>>edges[0][0])&1 else -1
        sign2=1 if (m>>edges[1][0])&1 else -1
        fixed[i]=(sign1,sign2)
    assert len(set(fixed.values()))==4
    for ext in product((-1,0,1),repeat=5):
        out=[]
        for axis in (0,1):
            for phase in (-1,1):
                v=[0]*9
                for i,x in zip(vpos,ext):v[i]=x
                for i,(j,k) in fixed.items():v[i]=phase*(j if axis==0 else k)
                out.append(tuple(v))
        yield ext,out
def search(path):
    start=time.monotonic();z=np.load(path)["primal"];p=[max(F(0),F.from_float(float(v))) for v in z];sw=sum(p);p=[x/sw for x in p]
    M=np.tensordot(np.array(list(map(float,p))),table(),axes=1)/math.factorial(8)
    b,L,H=F(3,125),F(1243,10000),F(3197,20000)
    params=list(product([F(1,14),F(1,8),F(1,4),F(1,2)],[F(-1),F(0),F(1)]))
    cache={};best=None;n=0;single=None
    def allfeat(v):
        if v not in cache:
            vs=np.asarray(v,dtype=float);xy=(vs[:,None]*vs[None,:]).ravel();sm=(vs[:,None]+vs[None,:]).ravel()
            ed=np.repeat((0,1),81);xy=np.tile(xy,2);sm=np.tile(sm,2);one=np.ones(162)
            cache[v]=np.stack([float(c)*one+float(C)*xy+float(m)*sm/2+ed*(1+xy+float(a)*sm)/4
             for (l,a) in params for c,C,m in [physical(b,L,H,l,a)]])
        return cache[v]
    for ext,pol in getpolicies():
        X=np.vstack([allfeat(v) for v in pol[:2]]);Y=np.vstack([allfeat(v) for v in pol[2:]])
        cov=X@M@Y.T
        si=X@M.sum(axis=1);sj=Y@M.sum(axis=0)
        if single is None or min(min(si),min(sj))<single:single=min(min(si),min(sj))
        i,j=np.unravel_index(cov.argmin(),cov.shape);v=float(cov[i,j]);n+=cov.size
        if best is None or v<best[0]:best=v,ext,pol[i//len(params)],pol[2+j//len(params)],params[i%len(params)],params[j%len(params)],si[i],sj[j]
    _,ext,x,y,(lx,ax),(ly,ay),sx,sy=best
    # F=Fraction site features; no hidden /4 floats: x,y must also be Fraction.
    fx=sitefeature(list(map(F,x)),ax,lx,b,L,H);fy=sitefeature(list(map(F,y)),ay,ly,b,L,H)
    dx=math.lcm(*(z.denominator for z in fx));dy=math.lcm(*(z.denominator for z in fy))
    vx=np.array([int(z*dx) for z in fx]);vy=np.array([int(z*dy) for z in fy]);N=table()
    iv=(N@vy)@vx;d=math.factorial(8)*dx*dy;assert max(map(abs,vx))*max(map(abs,vy))*40320<2**62
    m=sum(z*int(v) for z,v in zip(p,iv))/d;assert abs(float(m)-best[0])<2e-13
    res=dict(primal=path.name,sha256=hashlib.sha256(path.read_bytes()).hexdigest(),pairs=n,policies=243,minimum=str(m),display=float(m),cheapest_individual=single,product_arms=[str(sx),str(sy)],params=[list(x),list(y),str(lx),str(ax),str(ly),str(ay)],seconds=time.monotonic()-start)
    (D/("orth_"+path.stem+".json")).write_text(json.dumps(res,indent=2),encoding="utf-8")
    print(path.name,n,m,float(m),res["seconds"])
if __name__=="__main__":
    for p in (H/"c4_master"/"c4x240_primal.npz",H/"c2_global"/"ratchet"/"c3w240c_primal.npz"):search(p)

