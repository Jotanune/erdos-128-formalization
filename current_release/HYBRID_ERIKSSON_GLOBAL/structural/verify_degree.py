"""Independent labelled replay of the 6+2 and archived 7+1 counts. Exact finite weighted test."""
import os
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[key]="1"
import itertools,math,time,sys,gzip,pickle,json,hashlib
from pathlib import Path
from collections import Counter
import numpy as np
from fractions import Fraction as F
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/"sources"/"second"/"verify"))
from verify_zero_float import canon_graph,gen_tf_graphs_up_to
from degree_products import degree_pair_rows

def adjcode(a):
    return sum(int(a[i][j])<<k for k,(i,j) in enumerate(itertools.combinations(range(len(a)),2)))
def permcode(a,p,m):
    return sum(a[p[:,i],p[:,j]].astype(np.int32)<<k for k,(i,j) in enumerate(itertools.combinations(range(m),2)))
def test_labelled(data,G):
    per=list(itertools.permutations(range(6)))
    perm=np.asarray(list(itertools.permutations(range(8))),dtype=np.int16)
    Ns=data["counts"].astype(np.int32); keys=data["keys"]; c6,c7=[],[]
    for m in (6,7):
        lut=np.full(2**math.comb(m,2),-1,dtype=np.int16)
        for h,a in enumerate(G[m][1]):lut[adjcode(a)]=h
        (c6 if m==6 else c7).append(lut)
    aut=[sum(1 for p in per if all(g[i][j]==g[p[i]][p[j]] for i,j in itertools.combinations(range(6),2))) for g in G[6][1]]
    all7=D.parent/"global"/"ext7.pkl.gz"
    with gzip.open(all7,"rb") as f: tabs=pickle.load(f)
    table7=np.stack([tabs[i] for i in range(len(G[7][1]))])
    for column,adj in enumerate(G[8][1]):
        A=np.array(adj,dtype=np.int16)
        h6=c6[0][permcode(A,perm,6)];flags=perm[h6>=0];hist=h6[h6>=0]
        first=A[flags[:,:6],flags[:,6,None]].astype(np.int32)
        second=A[flags[:,:6],flags[:,7,None]].astype(np.int32)
        direct=np.zeros((len(G[6][1]),7,7),dtype=np.int32)
        for h in np.unique(hist):
            ix=hist==h;v=first[ix];w=second[ix];n=len(v)
            arr=direct[h];arr[0,0]=n;arr[0,1:]=v.sum(axis=0);arr[1:,0]=w.sum(axis=0);arr[1:,1:]=v.T@w
        for k,(h,i,j,num) in enumerate(keys):
            arr=direct[h];vals=np.array([arr[0,0],arr[0,i+1],arr[0,j+1],arr[i+1,j+1]])
            assert np.array_equal(vals*num,Ns[k,:,column]*aut[h]),(k,column)
        h7=c7[0][permcode(A,perm,7)]
        ids=np.where(h7>=0)[0];flags=perm[ids]
        masks=np.sum(A[flags[:,7,None],flags[:,:7]]<<(np.arange(7)[None,:]),axis=1)
        vals=np.bincount(h7[ids].astype(np.int32)*128+masks,minlength=len(tabs)*128).reshape(-1,128)
        assert np.array_equal(vals,table7[:,column,:]),column
    return dict(order8=len(G[8][1]),six_primitive_entries=int(Ns.size),seven_extension_entries=int(table7.size),
                global_ext7_sha=hashlib.sha256(all7.read_bytes()).hexdigest())

def test_physical(G,data):
    caps=[6,7,8,7,6,8,7];n=7;N=sum(caps)
    A=[[int((i-j)%n in (1,n-1)) for j in range(n)] for i in range(n)]
    deg=[sum(x*k for x,k in zip(row,caps)) for row in A]
    assert min(map(lambda x:F(x,N),deg))>=F(489,5000) and max(map(lambda x:F(x,N),deg))<=F(919,2500)
    def sub(v):return [[A[i][j] for j in v] for i in v]
    def weight(s):
        return math.prod(caps[v] for v in s)*math.factorial(len(s))//math.prod(math.factorial(m) for m in Counter(s).values())
    w=[0]*410;graphs=G[8][0];ids={m:h for h,m in enumerate(graphs)}
    for seq in itertools.combinations_with_replacement(range(n),8):w[ids[canon_graph(8,sub(seq))]]+=weight(seq)
    assert sum(w)==N**8 and data["masks"].tolist()==graphs
    raw=data["counts"].astype(np.int64);keys=data["keys"]
    perm=list(itertools.permutations(range(6)));pis=list(itertools.combinations(range(6),2))
    info={}
    for h,g in enumerate(G[6][1]):
        learn={}
        for p in perm:
            code=sum(g[p[i]][p[j]]<<k for k,(i,j) in enumerate(pis))
            learn.setdefault(code,[]).append(tuple(np.argsort(p).tolist()))
        for code,inv in learn.items():info[code]=h,inv[0]
    grouped={}
    for ix,(h,i,j,sz) in enumerate(keys):grouped.setdefault(int(h),[]).append((ix,int(i),int(j),int(sz)))
    pairs_by_type={}
    for h,these in grouped.items():
        g=G[6][1][h]
        az=[p for p in perm if all(g[p[i]][p[j]]==g[i][j] for i,j in pis)]
        pairs_by_type[h]=[(ix,set((p[i],p[j]) for p in az),sz) for ix,i,j,sz in these]
    direct=[[0]*4 for _ in keys]
    for seq in itertools.combinations_with_replacement(range(n),6):
        h,p=info[adjcode(sub(seq))];B=weight(seq);degrees=[deg[seq[v]] for v in p]
        for ix,pairs,sz in pairs_by_type[h]:
            assert len(pairs)==sz
            row=direct[ix]
            row[0]+=B*N*N*sz;row[1]+=B*N*sum(degrees[i] for i,j in pairs)
            row[2]+=B*N*sum(degrees[j] for i,j in pairs);row[3]+=B*sum(degrees[i]*degrees[j] for i,j in pairs)
    # Use arbitrary precision. Normalized coefficients divide by 56 times the pair orbit size.
    lifted=np.tensordot(raw.astype(object),np.array(w,dtype=object),axes=([2],[0]))
    assert (lifted==56*np.array(direct,dtype=object)).all()
    slack=[]
    for label,v,d in degree_pair_rows():
        value=F(sum(int(a)*b for a,b in zip(v,w)),d*N**8);assert value>=0
        if value:slack.append(value)
    return dict(graph="C7",weights=caps,total=N,min_degree=str(F(min(deg),N)),max_degree=str(F(max(deg),N)),
            iid_eight_types=sum(z>0 for z in w),positive_rows=len(slack),nonnegative_rows=1473,
            nonzero_min=str(min(slack)),six_vs_eight_energy_residual=0)
if __name__=="__main__":
    start=time.monotonic();G=gen_tf_graphs_up_to(8)
    with np.load(D/"degree_pair_primitives.npz") as data:
        rec=test_labelled(data,G);print("labelled",rec,flush=True)
        rec["physical"]=test_physical(G,data);rec["elapsed"]=time.monotonic()-start
        (D/"degree_pair_receipt.json").write_text(json.dumps(rec,indent=2),encoding="utf-8")
        print(rec["physical"],rec["elapsed"])

