import os
for opt in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):os.environ[opt]="1"
import subprocess,sys
from pathlib import Path
p=Path(__file__).parent
for name in sys.argv[1:]:
    assert name in ("improve","floors","replay")
    z=subprocess.run([sys.executable,"-B",str(p/("lift239_"+name+".py"))],timeout=590)
    if z.returncode:raise SystemExit(z.returncode)

