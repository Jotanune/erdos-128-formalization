from pathlib import Path
import os
for k in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS'):os.environ[k]='1'
from fractions import Fraction as F
import hashlib,json
h=Path(__file__).resolve().parent
sha=lambda k:hashlib.sha256((h/k).read_bytes()).hexdigest()
t=F(4889,200000);p=json.loads((h/'regional_4889_200000.json').read_bytes())
assert not p['B05']['open'] and sum(p['B05']['counts'].values())==189
assert all(F(x)>0 for x in p['B05_ends'])
assert len(p['B07']['knots'])==257 and F(p['B07']['knots'][0])==F(4339,10000) and F(p['B07']['knots'][-1])==F(439,1000)
assert all(F(p['B07']['knots'][j])<F(p['B07']['knots'][j+1]) for j in range(256))
assert F(p['B07']['cubic_gap'])>0 and F(p['B07']['derivative_upper'])<0 and all(F(x)>0 for x in p['B07']['compact_minima'].values())
assert F(p['B08']['min_gap'])>0 and F(p['B09']['min_gap'])>0
mods=['B03FloorMoment','B03FloorPhysical','IndCapFloor','WedgeToEveryCut']
hashes={}
for n in mods:
 for ext in ('.lean','.olean','.log'):
    name=n+ext;hashes[name]=sha(name)
 text=(h/(n+'.log')).read_text(encoding='utf-8-sig')
 assert not any(c in text for c in ('error:','sorryAx','warning:')) and 'depends on axioms' in text
for f in ['regional_4889_200000.json','regional_floor.py','stretch_native.py','guards_replayed.json','floor_freeze.py']:hashes[f]=sha(f)
o=dict(threshold=str(t),strict_gain_against_489=str(F(489,20000)-t),low_cut='B03FloorPhysical.b03_floor_physical',independence_mass_lt='919/2500',upper_density_le='3197/10000',b05_terminal_count=189,b05_exterior=p['B05_ends'],b07_join=p['B07']['join'],b07_gap=p['B07']['cubic_gap'],b08_gap=p['B08']['min_gap'],b09_gap=p['B09']['min_gap'],formal_scope='B03 and independent mass cap and high-density cap are physical Lean theorems; B05/B07/B08/B09 reach WedgeToEveryCut via original physical proofs and the re-evaluated rational inputs. Their four inequalities remain explicit inputs to WedgeToEveryCut in Lean.',file_sha256=hashes)
(h/'floor_wedge_receipt.json').write_text(json.dumps(o,indent=2))
print(sha('floor_wedge_receipt.json'))

