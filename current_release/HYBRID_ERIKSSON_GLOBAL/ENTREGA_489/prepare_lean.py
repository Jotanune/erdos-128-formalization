from pathlib import Path
import os,json,sys
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[k]="3"
from fractions import Fraction as F
here=Path(__file__).resolve().parent;h=here.parent
sys.path.insert(0,str(h/"audit"));data=json.loads((here/"external_counter_fullH.json").read_bytes())
src=(h/"audit"/"example_certificate.py").read_text("utf8")
for record in data["params"]:
    if record["cap"]!="3197/10000":continue
    mod="Contraction"+("Linear" if record["family"]=="e2lin" else "Square")
    s=src.replace('here=Path(__file__).resolve().parent','here=destination')
    s=s.replace('F(489,20000),F(0),F(1,8),F(1,4),F(3197,10000)', 'parameters')
    s=s.replace('RegionalExample.lean',mod+'.lean').replace('regional_example.json',mod+'.json').replace('HybridEriksson','HybridEriksson.'+mod)
    params=(F(489,20000),*(F(record[k]) for k in ("d","k","lam","cap")))
    exec(compile(s,mod,"exec"),dict(__file__=str(here/"prepare_lean.py"),parameters=params,destination=here))

