from pathlib import Path
from fractions import Fraction as F
import os
for k in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS'):os.environ[k]='1'
h=Path(__file__).resolve().parent
a=F(3677,10000);t=F(6111,250000);psi=3*a*a/2-5*a/4+F(9,32)
s=(h/'IndCap489.lean').read_text(encoding='utf-8-sig')
s=s.replace('489/20000',str(t)).replace('919/2500',str(a)).replace('152779/6250000',str(psi)).replace('large_independent_at_489','large_independent_deep').replace('bad_independent_cap','deep_independent_cap').replace('bad_density_upper','deep_density_upper')
(h/'DeepCap.lean').write_text(s,encoding='utf-8')
s=(h/'WedgeToEveryCut.lean').read_text(encoding='utf-8-sig')
s=s.replace('import B03FloorPhysical\nimport IndCapFloor','import DeepCap').replace('namespace SparseHalfSuite.Cuts.HybridWedge','namespace SparseHalfSuite.Cuts.DeepWedge').replace('end SparseHalfSuite.Cuts.HybridWedge','end SparseHalfSuite.Cuts.DeepWedge').replace('axioms SparseHalfSuite.Cuts.HybridWedge','axioms SparseHalfSuite.Cuts.DeepWedge').replace('4889/200000',str(t)).replace('919/2500',str(a))
s=s.replace('411/10000< insideCost','1/25< insideCost')
s=s.replace('∀ U, 1/25< insideCost (matrixOf E) w U ∧','∀ U, 411/10000< insideCost (matrixOf E) w U ∧')
s=s.replace('exact bad.not_gt (b03_floor_physical E sy ir tf Completion.discrete_completion_proved hw U h.1 contra)','have q := one_twenty_fifth_cut E sy ir tf Completion.discrete_completion_proved hw U h.1 contra\n    change 6111/250000≤beta A w at bad\n    change beta A w≤3/125 at q\n    linarith only [q,bad]')
s=s.replace('  refine ⟨⟨by linarith only [low],Completion.floor_density_upper sy ir tf hw bclHi bad⟩,\n    Completion.floor_independent_cap sy ir tf hw bad,?_⟩','  have high := Completion.deep_density_upper sy ir tf hw bclHi bad\n  change 2*energy A w≤3197/10000 at high\n  refine ⟨⟨by linarith only [low],high⟩,Completion.deep_independent_cap sy ir tf hw bad,?_⟩')
s=s.replace('⟨(floor S minS).trans_le c,by change','⟨by change 411/10000< insideCost A w U;linarith only [c,slope,high],by change')
(h/'DeepEveryCut.lean').write_text(s,encoding='utf-8')
print(psi,t-psi)

