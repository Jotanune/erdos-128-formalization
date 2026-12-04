from pathlib import Path
import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'): os.environ[k]='1'
h=Path(__file__).resolve().parent
for module in ['B03Moment','B03Physical','IndCap489']:
 s=(h/(module+'.lean')).read_text(encoding='utf-8')
 s=s.replace('489/20000','488999/20000000').replace('489/5000','488999/5000000')
 for a,b in [('B03Moment','B03TightMoment'),('b03_pure_price','b03_tight_pure_price'),('b03_physical','b03_tight_physical'),('large_independent_at_489','large_independent_at_tight'),('bad_independent_cap','tight_independent_cap'),('bad_density_upper','tight_density_upper')]:s=s.replace(a,b)
 out={'B03Moment':'B03TightMoment','B03Physical':'B03TightPhysical','IndCap489':'IndCapTight'}[module]
 (h/(out+'.lean')).write_text(s,encoding='utf-8')

