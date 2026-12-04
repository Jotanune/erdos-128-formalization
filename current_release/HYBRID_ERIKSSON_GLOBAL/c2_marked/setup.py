import os
for variable in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[variable]="3"
from pathlib import Path
import sys,json,time,itertools,math,hashlib,gzip,pickle
from fractions import Fraction as F
HERE=Path(__file__).resolve().parent
H=HERE.parent
sys.path.insert(0,str(H/"regional"))
from common import ARCH,restrict
restrict()
import numpy as np
from scipy import sparse

def read(p):return json.loads(Path(p).read_bytes())
def save(name,v):
    p=HERE/name;q=p.with_suffix(".tmp");q.write_text(json.dumps(v,indent=1,default=str),encoding="utf-8");q.replace(p)
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()

