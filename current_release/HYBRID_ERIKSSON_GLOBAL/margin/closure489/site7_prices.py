import os
for opt in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="1"
from fractions import Fraction as F
from pathlib import Path
from io import BytesIO
from functools import reduce
from math import gcd
import hashlib,json,numpy as np
from site7_rows import HERE,H,keys,row,cap_at
def data(tag):
    src=H/'c4_master';return sorted(src.glob(tag+'_*_primal.npz'))
def run():
    out={};ids=keys()
    for path in data('p9west2385')+data('p9east2385'):
        raw=path.read_bytes();sha=hashlib.sha256(raw).hexdigest();saved=HERE/('site7_'+sha[:20]+'.npz')
        if not saved.exists():saved.write_bytes(raw)
        assert hashlib.sha256(saved.read_bytes()).hexdigest()==sha
        with np.load(BytesIO(raw)) as z:
            p=[max(F(0),F.from_float(float(v))) for v in z['primal']]
        assert len(p)==410;den=max(v.denominator for v in p);v=[int(x*den) for x in p];total=sum(v);assert total>0
        rec=[]
        for b in (F(477,20000),F(191,8000)):
            term=[]
            for key in ids:
                _,x,d=row(key,b);z=F(sum(p0*int(q) for p0,q in zip(v,x)),d*total)
                term.append([key,z])
            groups={}
            for role in sorted({p[0].split('_')[0] for p in term}):
                rr=sorted((x for x in term if x[0].startswith(role+'_')),key=lambda z:z[1])
                groups[role]=dict(count=len(rr),negatives=sum(y<0 for _,y in rr),rows=[[k,str(y)] for k,y in rr if y<0],minimum=[rr[0][0],str(rr[0][1])])
            rec.append(dict(b=str(b),cap=str(cap_at(b)),statistics=groups))
        name=path.name[:-11];out[name]=dict(sha=sha,snapshot=saved.name,total=total,targets=rec)
        print(name,[[q['b'],[(k,v['negatives'],float(F(v['minimum'][1]))) for k,v in q['statistics'].items()]] for q in rec],flush=True)
    (HERE/'site7_prices.json').write_text(json.dumps(out,indent=2),encoding='utf-8')
if __name__=='__main__':run()

