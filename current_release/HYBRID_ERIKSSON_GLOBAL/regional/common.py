import os
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[key]="3"
from pathlib import Path
import sys,json,hashlib,time,math,itertools,pickle,gzip
from fractions import Fraction as F
from collections import defaultdict,Counter
from functools import lru_cache
HERE=Path(__file__).resolve().parent
PROJECT=HERE.parent.parent
ARCH=PROJECT/"agent_489_boxes"
sys.path.insert(0,str(ARCH))
from round3_common import restrict
restrict()
import numpy as np
def read(p):return json.loads(Path(p).read_bytes())
def save(k,v):
    p=HERE/k;temp=p.with_suffix(p.suffix+".tmp");temp.write_text(json.dumps(v,indent=1,default=str,allow_nan=False),encoding="utf-8");temp.replace(p)
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
T=F(489,20000)

