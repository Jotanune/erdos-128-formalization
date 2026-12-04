from edge_flags import *
import hashlib,inspect,io,contextlib
sys.path.insert(0,str(HERE.parent/"structural"))
from verify_structural import named,true_beta
def energy(A,w,vs):
    return sum((w[i]*w[j] for i,j in itertools.combinations(vs,2) if A[i][j]),F(0))
def minkut(A,w):
    n=len(w);full=(1<<n)-1;N=math.lcm(*(z.denominator for z in w));v=[int(x*N) for x in w];E=[0]*(1<<n)
    for s in range(1,1<<n):
        l=s&-s;a=l.bit_length()-1;r=s^l;E[s]=E[r]+v[a]*sum(v[j] for j in range(n) if r>>j&1 and A[a][j])
    return F(min(E[s]+E[full^s] for s in range(1<<(n-1))),N*N)
def check():
    start=time.monotonic();rec=[]
    for name,G in named().items():
        n=len(G)
        for caps in ([1]*n,[1+(3*i+2)%7 for i in range(n)]):
            w=[F(k,sum(caps)) for k in caps];bt=true_beta(G,caps);i0=minkut(G,w);P=energy(G,w,range(n));lo={};cnt=0
            for u,v in itertools.combinations(range(n),2):
                if not G[u][v]:continue
                A=[j for j in range(n) if G[u][j]];B=[j for j in range(n) if G[v][j]];S=[j for j in range(n) if j not in A+B]
                a=sum(w[j] for j in A);b=sum(w[j] for j in B);r=sum((w[j] for j in S),F(0));e=energy(G,w,S);c=sum(w[j]*w[k] for j in A for k in B if G[j][k])
                stats={nm:P-c-m*e+nn*r*r-4*bt for nm,(m,nn) in coeffs().items()}
                stats["cut_R_using_actual_i"]=P-c-e+F(4,47)*r*r-2*i0;stats["variance_edge"]=P-c-4*bt*(1+(a-b)**2)
                for k,sl in stats.items():
                    assert sl>=0,(name,w,u,v,k,sl);lo[k]=min(sl,lo.get(k,sl))
                cnt+=1
            rec.append(dict(graph=name,weights=caps,edges=cnt,min_cut=str(i0),true_beta=str(bt),minimum_slacks=lo))
    logs={}
    for cycle,file in (("060","verify_bounds.py"),("084","verify_independent.py"),("086","verify_bounds.py")):
        path=ROOT/f"nexus_region4/cycle_{cycle}"/file;sys.path.insert(0,str(path.parent));buf=io.StringIO()
        # The historical checkers use integer/Fraction CPU operations and have no file writers.
        with contextlib.redirect_stdout(buf):
            env=dict(__name__="__main__",__file__=str(path));exec(compile(path.read_text(encoding="utf-8-sig"),str(path),"exec"),env)
        for thread in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[thread]="1"
        logs[cycle]=dict(output=buf.getvalue().strip(),sha256=hashlib.sha256(path.read_bytes()).hexdigest())
    localout("physical_gate.json",dict(witnesses=rec,archival_replays=logs,seconds=time.monotonic()-start));print("OK",sum(v["edges"] for v in rec),logs,flush=True)
if __name__=="__main__":check()
