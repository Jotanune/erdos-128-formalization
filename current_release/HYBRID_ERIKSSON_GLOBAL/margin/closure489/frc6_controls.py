import os
for opt in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"): os.environ[opt]="3"
from frc6_prove import adj,pack
from frc6_rows import *
import ast,random,sys
# Import only the three pure graph routines without running foreign module startup or changing thread limits.
def load_named():
    p=H/'structural/verify_structural.py';tree=ast.parse(p.read_text(encoding='utf-8-sig'))
    funcs=[node for node in tree.body if isinstance(node,ast.FunctionDef) and node.name in ('matrix','named','true_beta')]
    scope=dict(F=F,combinations=itertools.combinations)
    exec(compile(ast.Module(body=funcs,type_ignores=[]),str(p),'exec'),scope)
    return scope['named'](),scope['true_beta']
def mincut(g,w):
    n=len(w);full=2**n-1;E=[0]*(full+1)
    for s in range(1,full+1):
        bit=s&-s;i=bit.bit_length()-1;past=s^bit
        E[s]=E[past]+w[i]*sum(w[j]*g[i][j] for j in range(n) if (past>>j)&1)
    return F(min(E[s]+E[full^s] for s in range(full+1)),sum(w)**2),F(2*E[full],sum(w)**2)
def run():
    data=get(HERE/'frc6_portfolio.json')
    labs={r['label'] for s in data.values() for r in s['candidates']}
    per={}
    for lab in sorted(labs):
        t,mode,q,sg=parse(lab);per.setdefault(t,[]).append((lab,F(mode) if mode!='MC' else F(1,8),dict(zip(tables()[t][2],[q]+[F(1) if s=='+' else F(-1) for s in sg]))))
    lookup={}
    for t,code in enumerate(get(H/'audit/bridge_tables.json')['graph6_masks']):
        g=adj(code,6)
        for p in itertools.permutations(range(6)):lookup.setdefault(pack(g,p),(t,p))
    gs,beta=load_named();rng=random.Random(65128);out={}
    for graph,g in gs.items():
        rec=[];n=len(g)
        for w in ([1]*n,[1+(7*i+1)%5 for i in range(n)]):
            N=sum(w);b=beta(g,w);I,h=mincut(g,w);assert h>=8*b
            mins=[None,None];types=set();labels=set();coll=0
            edges=[(u,v) for u,v in itertools.combinations(range(n),2) if g[u][v]]
            for z in range(384):
                r=rng.sample(range(n),6) if n>=6 and z%2 else rng.choices(range(n),weights=w,k=6)
                coll+=len(set(r))<6;t,p=lookup[pack(g,r)];types.add(t)
                if t in per:
                    lab,ell,policy=rng.choice(per[t]);labels.add(lab)
                else:
                    ell=F(1,12);policy={i:F(rng.choice([-1,1])) if i else F(2,7) for i in tables()[t][2]}
                signatures=[sum(g[u][v]<<j for v,j in zip(r,p)) for u in range(n)]
                assert all(not signatures[u]&signatures[v] for u,v in edges)
                s=[policy[c] for c in signatures];den=math.lcm(*(x.denominator for x in s));sign=[int(den*x) for x in s]
                ds=[(den+a)*weight for a,weight in zip(sign,w)];dt=[(den-a)*weight for a,weight in zip(sign,w)]
                bill=F(sum(ds[i]*ds[j]+dt[i]*dt[j] for i,j in edges),(2*den*N)**2)
                signed=F(sum(2*w[i]*w[j]*(den**2+sign[i]*sign[j]) for i,j in edges),4*den**2*N**2)
                assert bill==signed
                m=F(sum(ds)-sum(dt),2*den*N);assert m==F(sum(a*weight for a,weight in zip(sign,w)),den*N)
                for k,slack in enumerate((bill-I,bill+((h/2-4*b)*ell/2-2*b)+((h/2-4*b)/(2*ell)-2*b)*m*m)):
                    assert slack>=0
                    mins[k]=slack if mins[k] is None else min(mins[k],slack)
            rec.append(dict(weights=w,beta=b,I=I,rho=h,pairs=384,collisions=coll,types=sorted(types),policies_from_portfolio=len(labels),min_MC=mins[0],min_HC=mins[1],max_identity_residual='0'))
        out[graph]=rec
    emit('frc6_controls.json',out)
if __name__=='__main__':run()
