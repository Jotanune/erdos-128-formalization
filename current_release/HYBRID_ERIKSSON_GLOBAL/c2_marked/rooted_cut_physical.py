"""Evaluate the cut-square formulas from graph capacities, including repeated marked vertices."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from rooted_cut_verify import *
import random
def test(tag):
    data=json.loads((C/(tag+"_cut_squares.json")).read_bytes());policies={}
    for r in data["rows"][:6]:
        _,h,mode,sg,z=r["family"].split("_");h=int(h);ms=masklist(types()[4][1][h])
        policies.setdefault(h,[]).append((mode,dict(zip(ms,sg)),dict(zip(ms,map(int,z.split("."))))))
    rng=random.Random(128);out={}
    for name,G in named().items():
        n=len(G);E=[(i,j) for i,j in itertools.combinations(range(n),2) if G[i][j]];stats=[]
        for w in ([1]*n,[1+(j*7+1)%5 for j in range(n)]):
            M=sum(w);b=true_beta(G,w);power=sum(w[i]*w[j] for i,j in E);P=F(power,M*M)
            acc=[0]*(1<<n);deg=[sum(w[j]*G[i][j] for j in range(n)) for i in range(n)]
            for s in range(1,len(acc)):
                e=s&-s;i=e.bit_length()-1;pre=s^e
                acc[s]=acc[pre]+w[i]*(deg[i]-2*sum(w[j]*G[i][j] for j in range(n) if (pre>>j)&1))
            I=F(power-max(acc),M*M);best=None;tests=0;repeats=0
            for _ in range(2400):
                rs=tuple(rng.randrange(n) for _ in range(4))
                for h,pp in policies.items():
                    typ=types()[4][1][h]
                    if any(G[rs[i]][rs[j]]!=typ[i][j] for i,j in itertools.combinations(range(4),2)):continue
                    sig=[sum(G[i][r]<<k for k,r in enumerate(rs)) for i in range(n)]
                    for mode,sign,val in pp:
                        mask=sum(1<<j for j in range(n) if sign[sig[j]]=="+")
                        m=sum(w[j] for j in range(n) if mask>>j&1);s=F(2*m,M)-1;i=F(power-acc[mask],M*M)
                        v=F(sum(w[j]*val[sig[j]] for j in range(n)),M)
                        mg=i-I if mode=="MC" else i-2*b*(1+s*s)+(P-4*b)*(F(mode)+s*s/F(mode))/2
                        assert mg>=0 and mg*v*v>=0
                        best=mg if best is None else min(best,mg);tests+=1;repeats+=len(set(rs))<4
            stats.append(dict(beta=str(b),floor=str(I),rooted_tests=tests,repeated=repeats,minimum=str(best) if tests else None))
        out[name]=stats
    assert len(out)==6 and all(all(s["rooted_tests"] for s in rr) for rr in out.values())
    (C/(tag+"_cut_squares_physical.json")).write_text(json.dumps(out,indent=2),"utf8");print(sum(s["rooted_tests"] for rr in out.values() for s in rr))
if __name__=="__main__":test(sys.argv[1])
