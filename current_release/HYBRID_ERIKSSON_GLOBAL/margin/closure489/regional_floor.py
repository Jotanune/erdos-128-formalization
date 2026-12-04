from pathlib import Path
import os
for k in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS'):os.environ[k]='1'
import hashlib,json,sys
from fractions import Fraction as F
h=Path(__file__).resolve().parent;root=h.parents[2]
sys.path.insert(0,str(root/'nexus_bound'));sys.path.append(str(root/'nexus_bound/.venv/Lib/site-packages'))
from cycles.b03 import audit_certificate as b03
from cycles.b05 import audit_certificate as b05
from cycles.b07 import audit_certificate as b07
from cycles.b08 import audit_certificate as b08
from cycles.b09 import audit_certificate as b09
leaves=b05.geometry(json.loads((b05.READERS/b05.SOURCE).read_bytes())['events'])
readers=b05.open_readers()
def cutoff(t):
    old=b07.proof_at
    join=F(439,1000); il=F(2,47); cap=F(3197,20000)
    ends=[b07.LEFT+(join-b07.LEFT)*k/256 for k in range(257)]
    rows=[b07.compact_cell(t,b07.Interval(a,b)) for a,b in zip(ends,ends[1:])]
    z=1-2*join;dev=12*t-6*(cap-il)+12*cap*z;gap=t-b07.cubic_value(join,il,cap,F(1,3))
    assert dev<0 and gap>0 and t>il/2
    return dict(join=join,cubic_gap=gap,derivative_upper=dev,compact_minima={k:min(r[k] for r in rows) for k in rows[0]},knots=ends)
def density(t):
    raw=json.loads((root/'nexus_bound/cycles/b08/density_cap_151_1000_8_T48899_2000000.json').read_bytes())['results']
    psi=F(3,2)*b08.ALPHA**2-F(5,4)*b08.ALPHA+F(9,32)
    assert psi==F(152779,6250000)<t and F(3,128)<t<F(1,32)
    v,d=b08.shifted_at(t,b08.LEFT,b08.ETA);assert v<0<d and 2/(1+4*t)-8<0
    assert 0<b08.EPS<b08.ETA and (b08.ETA-b08.EPS)**2/4<8*t*b08.EPS
    ends=[b08.LEFT+(b08.RIGHT-b08.LEFT)*F(j,8) for j in range(9)]
    result=[]
    for a,b,row in zip(ends[:-1],ends[1:],raw,strict=True):
        assert tuple(map(F,row['x']))==(a,b)
        cs=b08.cell(a,b,t,F(row['n_guard']))
        assert cs['price_slope_upper']<0 and cs['gap']>0
        result.append(cs)
    return dict(target=t,cells=result,min_gap=min(c['gap'] for c in result))
def budget(t):
    tbl=root/'nexus_bound/cycles/b09/joint_budget_488899_20000000_3197_20000_8.json'
    blob=json.loads(tbl.read_bytes());rr,=[r['cells'] for r in blob['results'] if F(r['penalty'])==b09.PENALTY]
    assert F(152779,6250000)<t and F(3,128)<t<F(1,32)
    a,d=b09.degree_quadratic(t,b09.LEFT,b09.ETA);assert a<0<d and (b09.ETA-b09.EPS)**2<32*t*b09.EPS
    ends=[b09.LEFT+(b09.RIGHT-b09.LEFT)*F(j,8) for j in range(9)];cs=[]
    for a,b,r in zip(ends[:-1],ends[1:],rr,strict=True):
        assert tuple(map(F,r['x']))==(a,b)
        x=b09.check_cell(a,b,t,F(r['n0']),F(r['tangent']))
        for v in x['endpoints']:assert v['gap']>0 and v['slope_upper']<0
        cs.append(x)
    return dict(target=t,cells=cs,min_gap=min(v['gap'] for q in cs for v in q['endpoints']))
if __name__=='__main__':
    out={}
    for s in sys.argv[1:]:
        t=F(s);d=out[s]={}
        for name,fn in [('B05',lambda:b05.cover(t,leaves,readers)),('B05_ends',lambda:b05.exterior_gaps(t)),('B07',lambda:cutoff(t)),('B08',lambda:density(t)),('B09',lambda:budget(t))]:
            try:
                d[name]=fn()
                if name=='B05':assert not d[name]['open'] and sum(d[name]['counts'].values())==189
            except AssertionError as e:
                tb=e.__traceback__
                while tb.tb_next:tb=tb.tb_next
                d[name]=dict(error=tb.tb_frame.f_code.co_name,line=tb.tb_lineno)
            print(s,name,(d[name].get('error','PASS') if isinstance(d[name],dict) else 'PASS'),flush=True)
        file=h/('regional_'+str(t.numerator)+'_'+str(t.denominator)+'.json')
        file.write_text(json.dumps(d,default=str,indent=2))


