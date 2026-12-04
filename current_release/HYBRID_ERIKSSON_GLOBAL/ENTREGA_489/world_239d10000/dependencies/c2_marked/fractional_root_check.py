"""Independently count conditional fractional purchases, with finite-graph controls."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from rooted_cut_verify import *
import random
from fractions import Fraction as F

@lru_cache(None)
def checked(key,b,h,I):
    family,typ,mode,q,gs,vs=key.split("_")
    typ,q=int(typ),int(q);g=np.asarray([int(x) for x in gs.split(".")]);v=np.asarray([int(x) for x in vs.split(".")])
    assert family=="FRC4" and q>0 and max(abs(g))<=q<=1000 and max(abs(v))<=100000
    assert len(g)==len(v)==len(masklist(types()[4][1][typ]))
    if mode=="MC":bias,curv=-I,F(0)
    else:
        ell=F(mode);assert ell>0 and h>=8*b
        bias=(h/2-4*b)*ell/2-2*b;curv=(h/2-4*b)/(2*ell)-2*b
    den=math.lcm(4,bias.denominator,curv.denominator)
    ids,flag,edge=embeddings(4,typ);num=np.zeros(len(ids),dtype=object)
    for (a,c),ee in zip(itertools.combinations(range(4),2),edge):
        j,k=[i for i in range(4) if i not in (a,c)];gg=(g[flag[:,a]]*g[flag[:,c]]).astype(object)
        coef=int(bias*den)*q*q+int(curv*den)*gg+ee.astype(object)*(q*q+gg)*(den//4)
        num+=4*(v[flag[:,j]]*v[flag[:,k]]).astype(object)*coef
    z=np.zeros(410,dtype=object);np.add.at(z,ids,num)
    return [F(int(x),den*q*q*40320) for x in z]

def physical(rows):
    policies=[]
    for key in rows:
        _,t,mode,q,gs,vs=key.split("_");t,q=int(t),int(q);masks=masklist(types()[4][1][t])
        policies.append((t,mode,q,dict(zip(masks,map(int,gs.split(".")))),dict(zip(masks,map(int,vs.split("."))))))
    rng=random.Random(128);out={}
    for name,G in named().items():
        n=len(G);edges=[(i,j) for i in range(n) for j in range(i) if G[i][j]];stats=[]
        for w in ([1]*n,[1+(j*7+1)%5 for j in range(n)]):
            M=sum(w);m=sum(w[i]*w[j] for i,j in edges);P=F(m,M*M);b=true_beta(G,w)
            cuts=[0]*(1<<n);deg=[sum(w[j]*G[i][j] for j in range(n)) for i in range(n)]
            for s in range(1,len(cuts)):
                unit=s&-s;i=unit.bit_length()-1;past=s^unit
                cuts[s]=cuts[past]+w[i]*(deg[i]-2*sum(w[j]*G[i][j] for j in range(n) if past>>j&1))
            I=F(m-max(cuts),M*M);small=None;repeat=count=0
            for _ in range(400):
                root=tuple(rng.randrange(n) for _ in range(4));sg=[sum(G[i][r]<<k for k,r in enumerate(root)) for i in range(n)]
                for t,mode,q,g,v in policies:
                    T=types()[4][1][t]
                    if any(G[root[i]][root[j]]!=T[i][j] for i,j in itertools.combinations(range(4),2)):continue
                    a=[g[z] for z in sg];ss=F(sum(w[i]*a[i] for i in range(n)),M*q)
                    ii=F(sum(w[i]*w[j]*(q*q+a[i]*a[j]) for i,j in edges),2*M*M*q*q)
                    plus=[w[i]*(q+a[i]) for i in range(n)];minus=[w[i]*(q-a[i]) for i in range(n)]
                    assert ii==F(sum(plus[i]*plus[j]+minus[i]*minus[j] for i,j in edges),4*M*M*q*q)
                    assert ii>=I
                    mg=ii-I if mode=="MC" else ii-2*b*(1+ss*ss)+(P-4*b)*(F(mode)+ss*ss/F(mode))/2
                    assert mg>=0;small=mg if small is None else min(small,mg)
                    repeat+=len(set(root))<4;count+=1
            assert count;stats.append(dict(count=count,repeated=repeat,min_slack=str(small),identity_error=0))
        out[name]=stats
    assert len(out)==6;return out

def main(tags):
    from fractional_root import row,rational_best
    compared=0;rows=[];wins=[]
    for tag in tags:
        rec=json.loads((C/(tag+"_fractional_root.json")).read_bytes());p=np.array(rec["primal_mass"],dtype=object)
        s=sum(p);assert s==rec["mass_sum"]
        b,h,I=map(F,(rec["b"],rec["h"],rec["I"]))
        for r in rec["rows"]:
            key=r["family"];col=checked(key,b,h,I);_,z,d=row(key,b,h,I)
            assert col==[F(int(a),d) for a in z] and sum(p*col)/(s*10**10)==F(r["price"])
            if F(r["best_binary_same_square"])>=0:
                rg,rv=rational_best(key,b,h,I,p,s);assert rg==F(r["best_binary_same_square"]) and rv==F(r["price"])<0
                wins.append([tag,key,str(rv),str(rg)])
            rows.append(key);compared+=410
    out=dict(checked=compared,differences=0,wins=wins,controls=physical(sorted(set(rows))))
    (C/"fractional_root_gate.json").write_text(json.dumps(out,indent=2),"utf8");print(compared,len(wins),flush=True)
if __name__=="__main__":main(sys.argv[1:])
