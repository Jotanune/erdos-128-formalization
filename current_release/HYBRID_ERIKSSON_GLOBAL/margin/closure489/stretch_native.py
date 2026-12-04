from pathlib import Path
import os
for k in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS'):os.environ[k]='1'
h=Path(__file__).resolve().parent
for module in ['B03Moment','B03Physical','IndCap489']:
 s=(h/(module+'.lean')).read_text(encoding='utf-8')
 s=s.replace('489/20000','4889/200000').replace('489/5000','4889/50000')
 for a,b in [('B03Moment','B03FloorMoment'),('b03_pure_price','b03_floor_pure_price'),('b03_physical','b03_floor_physical'),('large_independent_at_489','large_independent_at_floor'),('bad_independent_cap','floor_independent_cap'),('bad_density_upper','floor_density_upper')]:s=s.replace(a,b)
 out={'B03Moment':'B03FloorMoment','B03Physical':'B03FloorPhysical','IndCap489':'IndCapFloor'}[module]
 (h/(out+'.lean')).write_text(s,encoding='utf-8')

