"""Evaluate products at actual cut and half energies on six weighted graphs. Count host prices twice."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from itertools import product,combinations
from fractions import Fraction as F
import hashlib,random,json
from functools import lru_cache
import numpy as np
from mass_cut import ROOT,kernel,pc,row,put,read,vector

def bounds(G,w):
    n=len(w);den=sum(w);full=(1<<n)-1
    mass=[0]*(full+1);en=[0]*(full+1);alpha=0
    for s in range(1,full+1):
        bit=s&-s;v=bit.bit_length()-1;r=s^bit
        mass[s]=mass[r]+w[v];en[s]=en[r]+w[v]*sum(w[i] for i in range(n) if (r>>i)&1 and G[v][i])
        if en[s]==0:alpha=max(alpha,mass[s])
    I=min(en[s]+en[full^s] for s in range(full+1));return F(alpha,den),F(I,den**2),F(2*en[full],den**2)

def run():
    data=list(ROOT.glob("*_masscut.json"));keys=sorted({record["key"] for p in data for record in read(p)["rows"]});assert keys
    extra=set()
    for key in keys:
        _,t,mode,sg,f,g=key.split("_")
        extra.add("_".join(["MCT",t,"MC",sg,f,g]))
    keys=sorted(set(keys)|extra)
    report={};rng=random.Random(30128);types=pc.types()[4][1];pairs=list(combinations(range(4),2));traces={}
    for key in keys:
        _,t,mode,s,f,g=key.split("_");t=int(t);code=tuple(types[t][i][j] for i,j in pairs)
        traces.setdefault(code,[]).append((key,t,mode,s,f,g))
    for title,G in pc.named().items():
        n=len(G);runs=[]
        roots={k:[] for k in traces};available=dict.fromkeys(traces,0)
        for r in product(range(n),repeat=4):
            k=tuple(G[r[i]][r[j]] for i,j in pairs)
            if k not in roots:continue
            available[k]+=1
            if len(roots[k])<12:roots[k].append(r)
            else:
                j=rng.randrange(available[k])
                if j<12:roots[k][j]=r
        for w in ([1]*n,[1+(3*i+1)%7 for i in range(n)]):
            M=sum(w);cap,I,h=bounds(G,w);b=pc.true_beta(G,w);assert h>=8*b
            minimum=None;minfactor=None;minbudget=None;tested=0
            for k,bindings in traces.items():
                for r in roots[k]:
                    sig=[sum(G[i][v]<<j for j,v in enumerate(r)) for i in range(n)]
                    for key,t,mode,sg,f,g in bindings:
                        masks=pc.masklist(types[t]);s=[1 if sg[masks.index(v)]=="+" else -1 for v in sig]
                        factors=[]
                        for lab in (f,g):
                            family=set(map(int,lab[1:].split(".")))
                            sites=[i for i in range(n) if sig[i] in family]
                            assert not any(G[i][j] for i,j in combinations(sites,2))
                            a=F(sum(w[i] for i in sites),M);factors.append(a if lab[0]=="m" else cap-a)
                        C=F(sum(G[i][j]*w[i]*w[j] for i,j in combinations(range(n),2) if s[i]==s[j]),M*M)
                        z=F(sum(v*u for v,u in zip(w,s)),M)
                        if mode=="MC":budget=C-I
                        else:
                            lam=F(mode);budget=C+(h/2-4*b)*(lam+z*z/lam)/2-2*b*(1+z*z)
                        assert min(budget,*factors)>=0
                        value=budget*factors[0]*factors[1]
                        minimum=value if minimum is None else min(minimum,value)
                        minfactor=min(factors) if minfactor is None else min(minfactor,*factors)
                        minbudget=budget if minbudget is None else min(minbudget,budget);tested+=1
            assert tested
            runs.append(dict(weights=w,alpha=cap,beta=b,cut=I,rho=h,products=tested,min_product=minimum,min_budget=minbudget,min_factor=minfactor))
        report[title]=runs
    assert len(report)==6
    cols=0;contrasts=0
    for path in data:
        rec=read(path);b,h,I=map(F,[rec[k] for k in ("b","h","I")]);p=np.array(rec["primal_mass"],dtype=object)
        for z in rec["rows"]:
            key=z["key"];x,dx=row(key,b,h,I);y,dy=row(key,b,h,I,True)
            assert np.array_equal(x*dy,y*dx) and F(int(p@x),rec["total"]*dx)==F(z["price"])<0
            cols+=len(x);contrasts+=z["strict_gain"]
    put(ROOT/"mass_cut_gate.json",dict(files={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in data},keys=keys,verified_prices=cols,separations_both_single_nonnegative=contrasts,physical=report))
    print("checked",len(keys),cols,contrasts,flush=True)
if __name__=="__main__":run()
