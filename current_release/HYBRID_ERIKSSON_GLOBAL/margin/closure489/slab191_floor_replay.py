import os
for opt in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="1"
from lift239_math import *
import importlib,subprocess
def run(k):
    from time import monotonic
    d=get(HERE/'slab191_chain.json');f=d['supplied_density_receipts'][int(k)];source=H/f
    p=get(source);b=F(p['T']);lo,hi=map(F,p['rho']);il,i=map(F,p['cut']);sys.path.insert(0,str(source.parent))
    mod='check_v'+source.name[1] if source.name.startswith('v') else 'check'
    t=monotonic();z=importlib.import_module(mod).replay(b,i,hi,il=il,rho_lo=lo)
    assert z==p['second'] and F(z['minimum'])>0
    emit('slab191_floor_'+k+'.json',dict(source=f,sha=sha(source),rho=[lo,hi],cut=[il,i],threshold=b,seconds=monotonic()-t,replay=z))
    print(source.name,z['verified'],z['empty'],flush=True)
if __name__=='__main__':
    if len(sys.argv)>1:run(sys.argv[1])
    else:
        for i in range(4):subprocess.run([sys.executable,'-B',__file__,str(i)],timeout=570,check=True)

