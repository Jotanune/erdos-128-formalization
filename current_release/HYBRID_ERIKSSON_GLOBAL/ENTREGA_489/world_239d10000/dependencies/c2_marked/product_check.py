"""Audit independent-set products by ordered embeddings, retrieving actual signature masks from the rule."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from rooted_cut_verify import *
from independent_products import kernel,coeff
from functools import lru_cache

def cap_at(b):
    if b>=F(239,10000):return F(93,250)
    assert b>=F(19,800)
    return F(373,1000)

def name(row):
    t=row["type"];masks,fs,_=kernel(t)
    def feature(k):
        fam=sorted(int(masks[i]) for i in fs[int(k[1:])]);return k[0]+":"+".".join(map(str,fam))
    return "IP4_"+str(t)+"_"+feature(row["first"])+"_"+feature(row["second"])+"_"+".".join(map(str,row["vector"]))

@lru_cache(None)
def checked(key,b):
    _,h,sk,tk,vs=key.split("_");t=int(h);masks=masklist(types()[4][1][t]);alpha=cap_at(b)
    def feature(k):
        kind,ls=k.split(":");fs=list(map(int,ls.split(".")));assert fs and set(fs)<=set(masks) and all(fs) and len(fs)==len(set(fs))
        assert all(i&j for i,j in itertools.combinations(fs,2))
        a=np.array([int(m in fs) for m in masks]);assert kind in ("c","m")
        return (alpha.numerator-alpha.denominator*a,alpha.denominator) if kind=="c" else (a,1)
    A,da=feature(sk);B,db=feature(tk);v=np.array([int(z) for z in vs.split(".")]);assert len(v)==len(masks) and max(abs(v))<=100000
    ids,flag,edge=embeddings(4,t);raw=np.zeros(len(ids),dtype=object)
    for i,j in itertools.permutations(range(4),2):
        k,l=(a for a in range(4) if a not in (i,j))
        raw+=2*A[flag[:,i]].astype(object)*B[flag[:,j]]*v[flag[:,k]]*v[flag[:,l]]
    num=np.zeros(410,dtype=object);np.add.at(num,ids,raw)
    return [F(int(w),da*db*40320) for w in num]

def production(key,b):
    _,h,sk,tk,v=key.split("_");t=int(h);masks,fams,_=kernel(t)
    def label(k):
        mode,ls=k.split(":");ids=tuple(sorted(masks.index(i) for i in map(int,ls.split("."))))
        return mode+str(fams.index(ids))
    a,d=coeff(t,label(sk),label(tk),cap_at(b),list(map(int,v.split("."))))
    return key,a,d

def physical(keys,alpha):
    import random
    rng=random.Random(243);out={}
    P={}
    for key in keys:
        _,t,s,u,z=key.split("_");t=int(t);P.setdefault(t,set()).update([tuple(map(int,f.split(":")[1].split("."))) for f in (s,u)])
    for name,G in named().items():
        n=len(G);counts=paid=0;worst=None
        for w in ([1]*n,[1+(7*j+1)%5 for j in range(n)]):
            M=sum(w)
            # Witnesses may have independent sets larger than the cap. Test the unconditional
            # completion implication at their own beta when this happens.
            b=true_beta(G,w)
            for _ in range(520):
                roots=tuple(rng.randrange(n) for _ in range(4))
                sig=[sum(G[i][r]<<k for k,r in enumerate(roots)) for i in range(n)]
                for t,fams in P.items():
                    g=types()[4][1][t]
                    if any(G[roots[i]][roots[j]]!=g[i][j] for i,j in itertools.combinations(range(4),2)):continue
                    for fam in fams:
                        S=[i for i in range(n) if sig[i] in fam];assert not any(G[i][j] for i,j in itertools.combinations(S,2))
                        a=F(sum(w[i] for i in S),M)
                        if a>=alpha: assert b<F(239,10000);paid+=1
                        else:
                            slack=alpha-a;worst=slack if worst is None else min(worst,slack)
                        counts+=1
        assert counts;out[name]=dict(configurations=counts,completion_checks=paid,min_cap_slack_when_admissible=str(worst))
    assert len(out)==6;return out

def audit(tags):
    rows=[];wins=0
    for tag in tags:
        rec=read(C/(tag+"_independent_products.json"));p=np.asarray(rec["primal_mass"],dtype=object);total=rec["mass_sum"]
        for r in rec["rows"]:
            key=name(r);a=checked(key,F(239,10000));_,q,d=production(key,F(239,10000))
            assert a==[F(int(x),d) for x in q] and sum(a*p)/(total*10**10)==F(r["price"])
            if F(r["first_price"])>=0 and F(r["second_price"])>=0:wins+=1
            rows.append(key)
    out=dict(checked=410*len(rows),wins=wins,differences=0,keys=sorted(set(rows)),physical=physical(rows,F(93,250)))
    (C/"product_gate.json").write_text(json.dumps(out,indent=2),"utf8");print(out["checked"],wins,flush=True)
def read(p):return json.loads(p.read_bytes())
if __name__=="__main__":audit(sys.argv[1:])
