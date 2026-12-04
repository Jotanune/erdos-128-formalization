"""Two marked independent classes and a feasible transfer in a fixed cut. Integer six-site columns."""
import os
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","NUMEXPR_NUM_THREADS"):os.environ[key]="1"
import itertools,sys,time,json,gzip,pickle,math
from pathlib import Path
from fractions import Fraction as F
import numpy as np
D=Path(__file__).resolve().parent
PROJECT=D.parent.parent
ARCH=PROJECT/"agent_489_boxes"
REG=D.parent/"regional"
M=F(919,2500);B=F(489,20000)
RULES=list(itertools.product((0,1,2),range(5))) # X,Y,any; neighbor0,neighbor1,both,0-only,1-only
ROOTS=list(itertools.product(range(2),repeat=3))
P=np.array(list(itertools.permutations(range(6))),dtype=int).T
def read(n):return json.loads(Path(n).read_bytes())
def build():
    with gzip.open(ARCH/"round3_base.pkl.gz","rb") as f:gs=pickle.load(f)["graphs"]
    NR=len(RULES)
    base=np.zeros((8,6,len(gs)),dtype=np.int16)
    transfer=np.zeros((8,NR,NR,3,len(gs)),dtype=np.int16)
    for k,(g,col) in enumerate(gs):
        A=np.array([[(v>>i)&1 for i in range(6)] for v in g],dtype=np.int16)
        Y=np.array(col)[P];X=1-Y
        e=A[P[2],P[3]]
        def classes(s):
            a=A[P[0],P[s]];b=A[P[1],P[s]]
            return np.array([((X[s],Y[s],1)[c])*((a,b,a*b,a*(1-b),b*(1-a))[m]) for c,m in RULES],dtype=np.int16)
        S2,S3,S4,S5=[classes(i) for i in (2,3,4,5)]
        root=4*Y[0]+2*Y[1]+A[P[0],P[1]]
        masks=np.array([X[2]*X[3],X[2]*Y[3]+Y[2]*X[3],Y[2]*Y[3]])
        for i in np.unique(root):
            g0=(root==i);edge=e[g0]
            base[i,:3,k]=masks[:,g0]@np.ones(len(edge),dtype=np.int16);base[i,3:,k]=masks[:,g0]@edge
            s,t=S2[:,g0],S4[:,g0]
            for j,site in enumerate((X[3],Y[3])):
                # mass(S) lin(T) - mass(T) lin(S), with lin = sum_T w_v d_f0(v)
                vals=(t*(edge*site[g0])[None,:])@s.T
                transfer[i,:,:,j,k]=vals-vals.T
            transfer[i,:,:,2,k]=(S4[:,g0]*S2[:,g0]*edge[None,:])@(S5[:,g0]*S3[:,g0]).T
    np.savez_compressed(D/"primitives.npz",base=base,exchange=transfer)
def cap(c,m,rt,M0,cut=True):
    must=((0,),(1,),(0,1),(0,),(1,))[m]
    return M0/2 if cut and c!=2 and any(rt[r]==c for r in must) else M0
def policies(box,g=False):
    if g:return [(F(1,2),F(1,2))]
    lo,hi=box[0];out=[]
    for a in map(F,("0","1/4","1/2","3/4","1")):
        x=lo if a>=F(1,2) else hi;p=(F(1,2)-a*x)/(1-x)
        out.append((a,p))
    return out
def decks():
    raw=np.load(D/"primitives.npz");return raw["base"],raw["exchange"]
def project8(p):
    sd=D.parent/"sources"/"second"/"verify";sys.path.insert(0,str(sd))
    from verify_zero_float import gen_tf_graphs_up_to,canon_graph
    G=gen_tf_graphs_up_to(8)
    with gzip.open(ARCH/"round3_base.pkl.gz","rb") as f:gs=pickle.load(f)["graphs"]
    idx={canon_graph(6,[[(r>>i)&1 for i in range(6)] for r in g]):j for j,(g,col) in enumerate(gs) if sum(col)==0}
    out=np.zeros(len(gs))
    for j,H in enumerate(G[8][1]):
        for subset in itertools.combinations(range(8),6):
            sub=[[H[u][v] for v in subset] for u in subset]
            out[idx[canon_graph(6,sub)]]+=p[j]/28
    return out
def loadcases():
    with gzip.open(ARCH/"round3_features.pkl.gz","rb") as f:own=pickle.load(f)["owner"]
    for s in ("pilot1","leaf7_0","leaf82_0","43","7","82"):
        f=REG/("E_"+s+"_any.npz")
        if f.exists():yield f.stem,[list(map(F,x)) for x in read(f.with_suffix(".json"))["box"]],np.load(f)["primal"][:1031],False
        f=ARCH/("round4_primal_"+s+"_small.json")
        if f.exists():
            r=read(f);phi=[0]*1031
            for i,v in zip(own,r["lambda_num"]):phi[i]+=int(v)
            yield "exact_"+s,[list(map(F,x)) for x in r["box_override"]],np.array(phi,dtype=float)/float(r["den"]),False
    f=sorted((D.parent/"global").glob("master_GU_*_d.npz"),key=lambda k:k.stat().st_mtime)[-1]
    yield f.stem,None,project8(np.load(f)["primal"]),True
def coeffs(base,ex,i,s,t,p,lam):
    a,b=p;v=[a*a,a*b,b*b];r=base[i]
    return sum((v[j]*(F(1,2)*r[3+j]-4*B*r[j]) for j in range(3)))+lam*(a*ex[i,s,t,0]+b*ex[i,s,t,1])-lam*lam*ex[i,s,t,2]
def scan():
    base,ex=decks();records={}
    for name,box,phi,isglobal in loadcases():
        v0=(base@phi)/720;ee=(ex@phi)/720;tested=0;worst=None;minpoint=None
        for i,rt in enumerate(ROOTS):
            mass=sum(v0[i,:3])
            if mass<1e-8:continue
            for p in policies(box,isglobal):
                a,b=map(float,p);vv=np.array([a*a,a*b,b*b])
                b0=vv@(v0[i,3:]/2-4*float(B)*v0[i,:3])
                for s,(cs,ss) in enumerate(RULES):
                    for t,(ct,st) in enumerate(RULES):
                        if isglobal and (cs!=2 or ct!=2):continue
                        if s==t:continue
                        M0=F(2,5) if isglobal else M
                        h=min((min(p) if cs==2 else p[cs])/cap(ct,st,rt,M0,not isglobal),
                              (1-max(p) if ct==2 else 1-p[ct])/cap(cs,ss,rt,M0,not isglobal))
                        if not h:continue
                        u=ee[i,s,t];total=b0+float(h)*(a*u[0]+b*u[1])-float(h)**2*u[2];tested+=1
                        z=dict(index=i,roots=rt,source=(cs,ss),target=(ct,st),baseline=list(map(str,p)),tau=str(h),slack=total,base=b0,
                            conditional=total/mass,root_mass=mass)
                        if worst is None or total<worst["slack"]:worst=z
                        if minpoint is None or total/mass<minpoint["conditional"]:minpoint=z
        records[name]=dict(tested=tested,minimum=worst,conditional_min=minpoint)
        print(name,tested,worst["slack"],minpoint["conditional"],flush=True)
    (D/"exchange_scan.json").write_text(json.dumps(records,indent=2),encoding="utf-8")
if __name__=="__main__":
    if not (D/"primitives.npz").exists():build()
    scan()

