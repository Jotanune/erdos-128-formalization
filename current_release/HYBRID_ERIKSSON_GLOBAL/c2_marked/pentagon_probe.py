"""Third-party pentagon inequality on all conditional signature classes of three sampled roots."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from pathlib import Path
from fractions import Fraction as F
import numpy as np,sys,json,math
from itertools import permutations,combinations
from functools import lru_cache
P=Path(__file__).resolve().parent;H=P.parent;C=H/"c4_master";sys.path.insert(0,str(H/"sources"/"second"/"verify"));import verify_zero_float as graph
def code(g,v):return sum(g[i][j]<<k for k,(i,j) in enumerate(combinations(v,2)))
def upper(q):
    d=10**8;n=math.isqrt(q.numerator*d*d//q.denominator)
    if n*n*q.denominator<d*d*q.numerator:n+=1
    return F(n,d)
def table():
    p=P/"pentagon_conditional.npz"
    if p.exists():
        with np.load(p) as f:return {int(k):f[k] for k in f}
    G=graph.gen_tf_graphs_up_to(8);raw={k:np.zeros((410,256,3),dtype=np.int32) for k,g in enumerate(G[3][1])}
    types={code(g,range(3)):k for k,g in enumerate(G[3][1])}
    for v,g in enumerate(G[8][1]):
        for rs in combinations(range(8),3):
            tail=[i for i in range(8) if i not in rs];degrees=[sum(g[i][j] for j in tail) for i in tail]
            pent=int(degrees==[2]*5);m=[]
            for i in range(5):
                a,b,c,d=[tail[j] for j in range(5) if i!=j]
                m.append(g[a][b]*g[c][d]+g[a][c]*g[b][d]+g[a][d]*g[b][c])
            for roots in permutations(rs):
                k=types.get(code(g,roots))
                if k is None:continue
                bits=[1<<sum(g[j][t]<<i for i,t in enumerate(roots)) for j in tail];allmask=0
                for bit in bits:allmask|=bit
                raw[k][v,allmask,0]+=pent;raw[k][v,allmask,1]+=sum(m)
                for skip,mm in enumerate(m):
                    if mm:
                        mask=0
                        for j,z in enumerate(bits):
                            if j!=skip:mask|=z
                        raw[k][v,mask,2]+=mm
    for A in raw.values():
        for i in range(8):
            for mask in range(256):
                if mask&(1<<i):A[:,mask,:]+=A[:,mask^(1<<i),:]
    np.savez_compressed(p,**{str(k):a for k,a in raw.items()});return raw
def test(tag):
    p=C/(tag+"_primal.npz")
    if p.exists():vals=np.load(p)["primal"];rec=json.loads((C/(tag+".json")).read_bytes());hi=F(rec["density"][1])
    else:
        rec=json.loads((C/(tag+".json")).read_bytes());vals=list(map(float,rec["primal"]));hi=F(rec["hi"])
    v=[max(F(0),F.from_float(float(z))) for z in vals];den=math.lcm(*(x.denominator for x in v));z=np.array([int(x*den) for x in v],dtype=object);D=sum(z)
    cs=upper(F(9,16000));ch=upper(F(9,8000)*hi);ans=[]
    for k,A in table().items():
        sums=(z@A.reshape(410,-1).astype(object)).reshape(256,3)
        seen=set()
        for mask,(five,m_s,m) in enumerate(sums):
            if five==0 or (five,m_s,m) in seen:continue
            seen.add((five,m_s,m))
            for mode,dif in (("homogeneous",cs*m_s/15-F(five,12)),("density",ch*m/15-F(five,12))):
                ans.append((F(dif,336*D),mode,k,mask))
    ans.sort();assert ans
    out=dict(tag=tag,density_hi=str(hi),evaluations=len(ans),negative=sum(x[0]<0 for x in ans),minimum=str(ans[0][0]),examples=[[str(x),s,k,m] for x,s,k,m in ans[:5]],external_input="Xu v1 Theorem 1; diagnostic only")
    (C/(tag+"_pentagon.json")).write_text(json.dumps(out,indent=2),"utf8");print(tag,len(ans),out["negative"],float(ans[0][0]),flush=True)
if __name__=="__main__":
    for tag in sys.argv[1:]:test(tag)
