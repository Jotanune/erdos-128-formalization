"""Separate the physical kernel statements from their 410-entry arithmetic replay."""
import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[k]="1"
from pathlib import Path
from hc_vertical_final import lean
P=Path(__file__).resolve().parent
def split():
 for q in range(14):
  name=f"HCRecordedPrices{q}";f=P/(name+".lean");t=f.read_text(encoding="utf-8").splitlines()
  if t[0]==f"import HCQuotes{q}":continue
  prefixes=(f"def frozen{q} ",f"def completeBook{q} ",f"theorem numerators{q} ")
  numerical=[s for s in t if s.startswith(prefixes)];assert len(numerical)==3
  lean(f"HCQuotes{q}",["HCVerifiedBuy"],numerical);f.write_text(f"import HCQuotes{q}\n"+"\n".join(s for s in t if not s.startswith(prefixes))+"\n",encoding="utf-8")
if __name__=="__main__":split()

