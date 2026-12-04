"""Independent exact check by univariate interpolation, plus rules and provenance."""
import os
for v in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'): os.environ[v]='1'
import itertools,json,hashlib,sys
from fractions import Fraction as Q
from math import comb
from pathlib import Path
here=Path(__file__).resolve().parent
def read(p):return json.loads(Path(p).read_bytes())
def hx(path):return hashlib.sha256(path.read_bytes()).hexdigest()
cert_path=here.parent/'global'/'cert_hybrid_24773_1000000.json'
er=here.parent/'sources'/'second'
cert=read(cert_path); orig=read(er/'certificates'/'erdos128_n8_31_1250.json')
assert (set(cert)-set(orig),set(orig)-set(cert))==({'description'},{'problem'})
for n in ('rule3_specs','rule4_specs'): assert orig[n]==cert[n]
b=Q(cert['beta_num'],cert['beta_den'])
assert b==Q(24773,1000000)
groups=['e2_lin_terms','e2_sos_terms','t3_terms','t4_terms']
strong=[(g,i,t) for g in groups for i,t in enumerate(cert[g]) if 'theta' in t]
sys.path.insert(0,str(er/'verify'))
from verify_zero_float import gen_tf_graphs_up_to
g3=gen_tf_graphs_up_to(3)
active=read(here/'global24773_active.json'); assert len(active)==len(strong)==2
tests={}; modules=[]
for (group,i,term),r in zip(strong,active):
    assert (group,i)==(r['group'],r['term_index'])
    if group=='e2_lin_terms':size=2;ti=0;rule=[1,2,3]
    else:
        size=3;assert group=='t3_terms';spec=cert['rule3_specs'][term['rule_idx']];ti=spec['ti'];rule=spec['pats']
    A=g3[size][1][ti]
    pot=[x for x in range(1<<size) if all(not A[u][v] or not (x&(1<<u) and x&(1<<v)) for u,v in itertools.combinations(range(size),2))]
    assert r['allowed']==pot and r['selected']==rule==[x for x in pot if x%4]
    assert [i for i,v in enumerate(term['y_int']) if v>0]==[r['H']] and min(term['y_int'])>=0
    assert (Q(*term['kap']),Q(*term['delta']))==(Q(1,2),0)
    name=r['module'];modules.append(name);ball=read(here/(name+'.json'))
    R,l,w,k,t=[Q(ball[key]) for key in ('R','lambda_','w0','kap','theta_new')]
    assert Q(ball['cap'])==Q(1,2) and R==Q(1,2)-8*b==Q(37727,125000) and l==Q(*term['lam']) and t==Q(*term['theta'])
    assert (k,w)==(Q(1,2),Q(1,2))
    t0=R/(R+2*w*b*l);assert 0<=t<t0<1
    end=Q(0);nn=0
    for a,c,arr in ball['tiles']:
        a,c=Q(a),Q(c);freq=list(map(Q,arr))
        assert a==end and c>a and min(freq)>=0 and len(freq)==5;end=c
        for g in range(5):
            mix=Q(g,4);h=a+(c-a)*mix
            pol=t*R*(h+l)**2*(1-h)-4*l*R*h*(1-h)+8*l*b*(w+k*h)*h*h*(1+h)
            assert pol==sum(binomial*comb(4,j)*mix**j*(1-mix)**(4-j) for j,binomial in enumerate(freq))
            nn+=1
    assert end==1
    tests[name]=dict(interpolation_points=nn,tiles=nn//5,lambda_=str(l),theta=str(t),source_multiplier=str(r['multiplier']))
assert cert['v8_2k2_a_int']==cert['v8_2k2_b_int']==0
modules.append('Global24773Scope')
for m in modules:
    log=(here/(m+'.log')).read_text(encoding='utf-8-sig')
    assert 'error:' not in log and 'sorry' not in log and 'depends on axioms:' in log
    assert (here/(m+'.olean')).exists()
    assert all(any(line.endswith(s) for s in ['[propext, Classical.choice, Quot.sound]','[propext, Classical.choice]','[propext]','does not depend on any axioms']) for line in log.splitlines() if line.strip())
src=['global24773_SCOPE.md','global24773_verify.py','global24773_generate.py','global24773_active.json','RegionalUP.lean','Global24773H6.json','Global24773H3.json','../global/cert_hybrid_24773_1000000.json','../global/verify_hybrid.py','../sources/second/verify/verify_zero_float.py']
src += [m+s for m in modules for s in ['.lean','.log']]
out=dict(beta=str(b),cap='1/2',R=str(R),tests=tests,regional_premises=[],lean_version='4.21.0',compile_warnings_as_errors=True,certificate_sha256=hx(cert_path),input_hashes={p:hx(here/p) for p in src})
dst=here/'global24773_receipt.json'
if '--record' in sys.argv and not dst.exists():dst.write_text(json.dumps(out,indent=2),encoding='utf-8')
else:assert read(dst)==out
print('Global MIT source and new exact cases verified:',sum(x['interpolation_points'] for x in tests.values()),'points;',len(modules),'Lean modules;',hx(dst))

