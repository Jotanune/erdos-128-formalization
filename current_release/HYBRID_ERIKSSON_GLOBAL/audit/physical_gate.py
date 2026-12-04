"""Independent exact tests for finite weighted graph inequalities, including zero classes.
The minima use pipage endpoint descent: a half minimizer may have at most one partial site.
"""
import os
for v in ("MKL_NUM_THREADS","OPENBLAS_NUM_THREADS","OMP_NUM_THREADS"): os.environ[v]="1"
import itertools,json,sys
from fractions import Fraction as F
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here/"pydeps"))
import networkx as nx
from upt import strengthened_theta,certify

def exact_half(cap,adj):
    n=len(cap); last=1<<n
    mass=[0]*last; edges=[0]*last
    for s in range(1,last):
        ib=s&-s; i=ib.bit_length()-1; q=s^ib
        mass[s]=mass[q]+cap[i]
        edges[s]=edges[q]+cap[i]*mass[q&adj[i]]
    total=sum(cap); H=total//2; best=total*total
    for q in range(last):
        rem=H-mass[q]
        if rem<0: continue
        if not rem: best=min(best,edges[q]);continue
        for i in range(n):
            if rem<=cap[i] and not ((q>>i)&1):
                best=min(best,edges[q]+rem*mass[q&adj[i]])
    return F(best,total**2),mass,edges

def audit(name,G):
    G=nx.convert_node_labels_to_integers(G)
    n=len(G); allmask=(1<<n)-1; adj=[sum(1<<j for j in G[i]) for i in G]
    assert sum(nx.triangles(G).values())==0
    unions={0}|{p|q for p in adj for q in adj}
    pairsets=set(); tuples=0
    for i,j,k,l in itertools.permutations(range(n),4):
        if G.has_edge(i,j) and G.has_edge(k,l) and not any(G.has_edge(a,b) for a,b in itertools.product((i,j),(k,l))):
            pairsets.add((adj[i]|adj[j]) & (adj[k]|adj[l]));tuples+=1
    binary=unions|pairsets
    info=[]
    for label,cap in [('uniform',[2]*n),('mild_skew',[2*(20+i%3) for i in range(n)]),('skew',[2*(1+i%3) for i in range(n)])]:
        b,mass,edge=exact_half(cap,adj);T=mass[-1];rho=F(2*edge[-1],T*T)
        assert rho>=8*b
        if name=='Clebsch' and label=='uniform':
            assert b==F(1,64) and tuples==480 and all(mass[s]==T//2 and edge[s]==16 for s in pairsets)
        if name=='Petersen' and label=='uniform':assert all(mass[s]==8 and edge[s]==0 for s in pairsets)
        rec=dict(name=name,profile=label,beta=str(b),rho=str(rho),matchings=tuples,binary_sets=len(binary),branches=[0,0],fractional_examples=0)
        if b==0:info.append(rec);continue
        def common(s,rU,rD,delta,k):
            return (F(1,2)+delta)*rD+(F(1,2)-delta)*rU+k*s*(rD-rU)-k*s*s*rho-delta*s*rho-2*b*(1+s*s)
        parameter=[(F(0),F(1,8),F(1,4)),(F(1,2),F(0),F(1,4)),(F(-1,4),F(1,4),F(4,5))]
        hslack=[];pslack=[];ids=[]; M=rho-8*b
        for S in binary:
            s=1-F(2*mass[S],T);rU=F(2*edge[S],T*T);rD=F(2*edge[allmask^S],T*T)
            rec['branches'][int(s<0)]+=1
            for delta,k,lam in parameter:
                C=common(s,rU,rD,delta,k);w=F(1,2)-delta
                for caprho in {rho,F(1,2)}:
                    t=strengthened_theta(b,delta,k,lam,caprho)
                    row=C+M/2*(s+t/(2*lam)*(s-lam)**2);hslack.append(row)
                    z=t*lam/2;o=1-t;q=t/(2*lam)
                    coeff=(w,1-w,z/2,-4*b*z-2*b,-4*b*o,-4*b*q-2*b,k,-k+q/2,-delta+o/2)
                    features=(rU,rD,rho,1,s,s*s,s*(rD-rU),s*s*rho,s*rho)
                    ids.append(sum(i*j for i,j in zip(coeff,features))-row)
                if s<=0:
                    h=-s; pslack.append((1-h)*(C+M*h/2)-2*b*(w+k*h)*h*h*(1+h))
        fracslack=[]
        for t in range(37):
            P=[F((i*i+t*i+t*t+2*i)%7,6) for i in range(n)]
            if t==0:P=[F(1)]*n
            if t==1:P=[F(0)]*n
            s=1-2*sum(w*p for w,p in zip(cap,P))/T
            def rr(v):return sum(2*cap[i]*cap[j]*v[i]*v[j] for i,j in G.edges)/T**2
            rU=rr(P);rD=rr([1-p for p in P])
            for delta,k,lam in parameter+[(F(-1,4),F(-1,4),F(1,3))]:
                fracslack.append(common(s,rU,rD,delta,k)+M*abs(s)/2)
            rec['fractional_examples']+=1
        assert min(hslack)>=0 and min(pslack,default=F(0))>=0 and max(map(abs,ids))==0 and min(fracslack)>=0
        rec.update(row_min=str(min(hslack)),strong_fill_min=str(min(pslack)) if pslack else None,feature_residual=str(max(map(abs,ids))),fractional_upt_min=str(min(fracslack)),rows=len(hslack))
        info.append(rec)
    return info
graphs={'C5':nx.cycle_graph(5),'Petersen':nx.petersen_graph(),'Grötzsch':nx.mycielski_graph(4),'C7':nx.cycle_graph(7),'Wagner':nx.cycle_graph(8),'Clebsch':nx.Graph()}
graphs['Wagner'].add_edges_from((i,i+4) for i in range(4))
graphs['Clebsch'].add_edges_from((i,i^j) for i in range(16) for j in (1,2,4,8,15))
data=[d for name,G in graphs.items() for d in audit(name,G)]
(here/'physical_gate.json').write_text(json.dumps(data,indent=2))
print('weighted graphs',len(data),'rows',sum(x.get('rows',0) for x in data),'fractional profiles',sum(x['fractional_examples'] for x in data))

