"""Show coverage from rational proposals before a separate independent recount."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from world_release import select,candidates,F,sys
for z in sys.argv[1:]:
    b=F(z);chain,gaps=select(candidates(b),b)
    print(b,len(chain),gaps,flush=True)

