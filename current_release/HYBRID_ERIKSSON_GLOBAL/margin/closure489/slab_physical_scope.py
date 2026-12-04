import os
for opt in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'): os.environ[opt]='1'
import ast,copy,functools,json,math,sys
from fractions import Fraction as F
from collections import Counter
from pathlib import Path
w=Path(__file__).resolve().parent;h=w.parents[1]
src=(h/'c2_physical/next/cubic.py').read_text('utf8')
fns=[n for n in ast.parse(src).body if isinstance(n,ast.FunctionDef) and n.name in ('ceiling','coefs')]
scope=dict(F=F,functools=functools,math=math);exec(compile(ast.Module(fns,type_ignores=[]),'frozen cubic recipe','exec'),scope)
sys.path.insert(0,str(h/'sources/second/verify'));from verify_zero_float import gen_tf_graphs_up_to
graphs=gen_tf_graphs_up_to(6)
def count(t,i):
    a=graphs[t][1][i]
    return sum(all(not a[v][u] or not (s>>v&1 and s>>u&1) for v in range(t) for u in range(v)) for s in range(1<<t))
def bern(a,b,c,d):
    initial=[a,a+b/3,a+2*b/3+c/3,a+b+c+d]
    st=[(initial,0)];nodes=0
    while st:
        be,dep=st.pop();nodes+=1
        if min(be)>=0:continue
        assert dep<40,be
        l=[be[0]];r=[be[-1]]
        while len(be)>1:
            be=[(x+y)/2 for x,y in zip(be,be[1:])];l.append(be[0]);r.append(be[-1])
        st.extend(((l,dep+1),(r[::-1],dep+1)))
    return nodes
out={}
for tag in ('121d5000','241d10000'):
    path=h/'ENTREGA_489'/('global_'+tag);meta=json.loads((path/'FREEZE.json').read_bytes());last=F(1243,5000);stats=Counter()
    for entry in meta['bins']:
        cert=json.loads((path/entry['proof']).read_bytes());b,lo,hi=map(F,(cert['b'],cert['lo'],cert['hi']));L,H=lo/2,hi/2
        assert 4*b<=L<H and lo==last;last=hi
        for label,wt in cert['active_rows']:
            key=label[0];k=key.split('_');assert F(wt)>0;stats['positive_rows']+=1
            if k[0] in ('ARMS','BAL','CUB','RATES'):
                if k[0] in ('ARMS','RATES'):t,idx=map(int,k[1:3]);q=3
                else:t,idx,q=5,int(k[1]),2
                ell=F(k[q]);a,kk=map(int,k[q+1:q+3]);assert abs(a)<=1 and abs(a)+abs(1+kk)<=2 and ell>0
                if k[0]=='RATES':
                    den=int(k[-2]);v=list(map(int,k[-1].split(',')));assert 0<den<=1000 and max(map(abs,v))<=den and len(v)==count(t,idx)
                else:assert set(k[-1])<=set('+-') and len(k[-1])==count(t,idx)
                if k[0]=='BAL' or k[0]=='CUB' or k[0]=='RATES' and t==5:
                    C=(H-4*b)/(2*ell)-kk*H
                    assert min(C+kk*L,C+kk*H)>0
                if k[0]=='CUB':
                    j=F(k[5]);assert abs(j)<=F(1,3)
                    co=scope['coefs'](b,ell,a,kk,j,L,H);assert co is not None
                    for rho in [L,H]:
                        B=C+kk*rho;J=co[-1];D=co[8]+(co[5]+a)*rho
                        alpha=co[0]+2*b+co[1]*rho
                        for sg in (-1,1):
                            stats['cubic_bernstein_nodes']+=bern(alpha,4*b-rho+sg*D,B,sg*J)
                            stats['cubic_endpoint_signs']+=1
                stats[k[0]]+=1
            elif k[0] in ('LG','RHOSOS'):
                if k[0]=='LG':
                    n,t,ti=map(int,k[1:4]);assert n+(4 if k[4]=='both' else 2)<=8 and t<=n
                    assert k[4] in ('lower','upper','both') and any(map(int,k[-1].split(',')))
                else:assert k[1] in ('lower','upper','both') and F(k[2]).denominator>0
                stats[k[0]]+=1
    assert last==F(3197,10000)
    out[tag]=dict(intervals=len(meta['bins']),checks=stats)
p=w/'slab_physical_scope.json';p.write_text(json.dumps(out,indent=2)+'\n','utf8');print(out)
