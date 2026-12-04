import os
for opt in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]='3'
from frc6_prove import *
from frc6_search import local,proxy,MODES,TARGETS
from frc6_controls import load_named
import random

def mappings():
    masks=get(H/'audit/bridge_tables.json')['graph6_masks']
    out={}
    for name,edges in [('Clebsch_root',[(0,1),(1,2),(2,3),(3,0),(0,4),(1,5)]),('three_edges',[(0,1),(2,3),(4,5)])]:
        for t,code in enumerate(masks):
            G=adj(code,6);p=next((p for p in itertools.permutations(range(6)) if all(G[p[i]][p[j]]==int((i,j) in edges or (j,i) in edges) for i,j in itertools.combinations(range(6),2))),None)
            if p is not None:
                out[name]=dict(type=t,canonical_mask=code,author_to_canonical=p,edges_in_author_labels=edges,signatures=tables()[t][2]);break
    return out

def clebsch_example(info):
    canonical=adj(info['canonical_mask'],6);g=load_named()[0]['Clebsch'];n=len(g)
    edges=[(i,j) for i,j in itertools.combinations(range(n),2) if g[i][j]]
    costs=[sum(1 for i,j in edges if ((s>>i)^(s>>j))&1==0) for s in range(1<<(n-1))]
    minimum=min(costs);cuts=[s for s,x in enumerate(costs) if x==minimum]
    rng=random.Random(652023)
    for it in range(500000):
        r=rng.sample(range(n),6)
        if any(canonical[i][j]!=g[r[i]][r[j]] for i,j in itertools.combinations(range(6),2)):continue
        obs=[sum(g[v][u]<<i for i,u in enumerate(r)) for v in range(n)]
        for s in cuts:
            policy={sig:1 if s>>i&1 else -1 for i,sig in enumerate(obs)}
            if any(policy[m]!=(1 if s>>i&1 else -1) for i,m in enumerate(obs)):continue
            return dict(example_root=r,example_optimal_cut_mask=s,observed=sorted(policy),unobserved=sorted(set(info['signatures'])-set(obs)),minimum_edges=minimum),policy
    raise RuntimeError('No matching signature-pure optimum')

def price(E,M,coeff,norm,q): 
    a,c,f,k=coeff
    return (a*sum(E.flat)+c*sum(M.flat)+f*(q@E@q)+k*(q@M@q))/norm

def go():
    catalog=mappings()
    ex,cp=clebsch_example(catalog['Clebsch_root'])
    results={}
    for tag,rec in get(HERE/'frc6_candidates.json').items():
        w=frozen(rec);tot=int(sum(w));norm=40320*tot;l,h=F(rec['l']),F(rec['h'])
        out={}
        for name,info in catalog.items():
            t=info['type'];flags=info['signatures'];p=info['author_to_canonical'];n=len(flags);e,m,_=tables()[t];E=pmatrix(e,w,n);M=pmatrix(m,w,n);mass=sum(M.flat)
            if name=='three_edges':
                def sg(f):
                    for i,j in [(0,1),(2,3),(4,5)]:
                        if f&(1<<p[i]):return F(1)
                        if f&(1<<p[j]):return F(-1)
                    return F(0)
                named={'recursive_EFPS':np.array([sg(f) for f in flags],dtype=object)}
            else:named={f'own_Fig1_style_extension_{z}':np.array([F(cp.get(f,z)) for f in flags],dtype=object) for z in (-1,1)}
            if name=='Clebsch_root':
                named['own_empty_zero']=np.array([F(0) if not f else F(cp.get(f,-1)) for f in flags],dtype=object)
            rr={}
            for b in TARGETS:
                I=floor_at(b,l,h);reg={};rng=np.random.default_rng(600128)
                starts=rng.choice([-1.,1.],size=(128,n));starts[0]=1
                for mode in MODES:
                    c=coef(mode,b,h,I);ef=E.astype(float)/int(mass);mf=M.astype(float)/int(mass);K=float(c[2])*ef+float(c[3])*mf
                    cand=np.vstack([local(K,True,starts),local(K,False,starts)])
                    bv,fv=proxy(cand,K);best=[score(E,M,c,norm,s) for s in cand[np.unique([np.argmin(bv),np.argmin(fv)])]]
                    named_px={name:price(E,M,c,norm,vs) for name,vs in named.items()}
                    reg[mode]=dict(named_prices=named_px,best_binary_found=min(v[0] for v in best),best_fractional_found=min(v[1] for v in best))
                rr[str(b)]=reg
            out[name]=rr
        results[tag]=out
    emit('frc6_BCL_comparison.json',dict(primary='https://arxiv.org/pdf/2103.14179',catalog=catalog,Clebsch_example=ex,prices=results))
if __name__=='__main__':go()
