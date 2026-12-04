"""Specialize the previously audited Bernstein proof generator to the two global active rows."""
import os
for v in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'): os.environ[v]='1'
import json,sys,itertools
from fractions import Fraction as F
from pathlib import Path
here=Path(__file__).resolve().parent
repo=here.parent/'sources'/'second';certpath=here.parent/'global'/'cert_hybrid_24773_1000000.json'
read=lambda p:json.loads(p.read_bytes())
cert=read(certpath);old=read(repo/'certificates'/'erdos128_n8_31_1250.json')
assert set(cert)-{'description'}==set(old)-{'problem'}
assert cert['rule3_specs']==old['rule3_specs'] and cert['rule4_specs']==old['rule4_specs']
b=F(cert['beta_num'],cert['beta_den']);assert b==F(24773,1000000)
sys.path.insert(0,str(repo/'verify'))
from verify_zero_float import gen_tf_graphs_up_to
from upt import strengthened_theta
G=gen_tf_graphs_up_to(3)
active=[]
for group in ('e2_lin_terms','e2_sos_terms','t3_terms','t4_terms'):
    for idx,term in enumerate(cert[group]):
        if 'theta' not in term:continue
        d,k,l,t=[F(*term[x]) for x in ('delta','kap','lam','theta')]
        assert (d,k)==(0,F(1,2)) and strengthened_theta(b,d,k,l,F(1,2))==t
        if group=='e2_lin_terms':
            size,ti,rule,H=2,0,[1,2,3],6
            assert l==F(1,12) and t==F(1480747023,1493633024)
        else:
            assert group=='t3_terms' and term['rule_idx']==0
            spec=cert['rule3_specs'][0]
            size,ti,rule,H=3,spec['ti'],spec['pats'],3
            assert spec['name']=='K2K1_union' and l==F(1,10) and t==F(2054801055,2077308928)
        adj=G[size][1][ti]
        assert [j for j,z in enumerate(term['y_int']) if z]!=[] and all(z>=0 for z in term['y_int'])
        assert [j for j,z in enumerate(term['y_int']) if z]==[H]
        allowed=[m for m in range(1<<size) if not any((m>>i)&(m>>j)&adj[i][j] for i,j in itertools.combinations(range(size),2))]
        assert [m for m in allowed if m&3]==rule
        name=f'Global24773H{H}';entry=dict(module=name,group=group,term_index=idx,H=H,lambda_=str(l),delta=str(d),kap=str(k),theta=str(t),root_adjacency=adj,allowed=allowed,selected=rule,cover_roots=[0,1],multiplier=term['y_int'][H])
        active.append(entry)
        # Reuse the reviewed exact generator's Bernstein tree and Lean ring proofs without changing its original files.
        script=(here/'example_certificate.py').read_text(encoding='utf-8')
        original='b,d,k,l,cap = F(489,20000),F(0),F(1,8),F(1,4),F(3197,10000)'
        assert script.count(original)==1
        script=script.replace(original,f'b,d,k,l,cap = F(24773,1000000),F(0),F(1,2),F({l.numerator},{l.denominator}),F(1,2)')
        script=script.replace('"RegionalExample.lean"',f'"{name}.lean"').replace('"regional_example.json"',f'"{name}.json"')
        script=script.replace('namespace HybridEriksson','namespace HybridEriksson.'+name).replace('end HybridEriksson','end HybridEriksson.'+name).replace('#print axioms HybridEriksson.regional_',f'#print axioms HybridEriksson.{name}.regional_')
        exec(compile(script,'parametrized_bernstein_generator','exec'),dict(__file__=str(here/'example_certificate.py')))
assert {s['H'] for s in active}=={3,6} and len(active)==2
(here/'global24773_active.json').write_text(json.dumps(active,indent=2))

