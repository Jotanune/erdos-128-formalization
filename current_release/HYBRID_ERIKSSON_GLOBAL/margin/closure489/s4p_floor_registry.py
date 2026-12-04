import os
for opt in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]='1'
from lift239_math import *
BAND=H/'c2_physical/next/cheap_improve/density_band'
records=[]
for path in sorted(BAND.glob('*bound_*.json')):
    d=get(path)
    if F(d['T']) not in {F(19,800),F(119,5000),F(477,20000),F(191,8000)}:continue
    for name,dig in d['sha256'].items():
        p=next(x for x in (path.parent/name,path.parent.parent/name) if x.exists())
        assert sha(p)==dig
    assert F(d['second']['minimum'])>0
    assert d['first']['margin'] not in (None,'None') and F(d['first']['margin'])>0 or d['first']['counts'].get('proved',0)==0
    records.append(dict(path=str(path.relative_to(H)).replace(os.sep,'/'),sha=sha(path),b=d['T'],rho=d['rho'],cut=d['cut']))
d=H/'c2_physical/next/cheap_improve/paired_19d800_3947d100000_3197d10000_0.json'
records.append(dict(path=str(d.relative_to(H)).replace(os.sep,'/'),sha=sha(d),b='19/800',rho=['0','3197/10000'],cut=['0','3947/100000']))
global_rows=[]
for b,f,mod in [('19/800','196871/5000000','margin/closure489/Floor2375.lean'),('119/5000','78999/2000000','c2_marked/FloorPrice119D5000.lean'),('477/20000','3962471/100000000','c2_marked/FloorPrice477D20000.lean'),('191/8000','396873/10000000','c2_marked/FloorPrice191D8000.lean')]:
    global_rows.append(dict(b=b,I=f,path=mod,sha=sha(H/mod)))
emit('s4p_floor_sources.json',dict(uniform=global_rows,regions=records))
print(len(records))

