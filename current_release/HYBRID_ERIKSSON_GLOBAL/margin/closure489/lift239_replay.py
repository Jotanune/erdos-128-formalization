"""Reprice the two anchors and one consumer using independent four-sample rows."""
import os
THREADS={"OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"}
for k in THREADS:os.environ[k]='1'
from lift239_math import *
import time
from functools import lru_cache
def run():
    # Project dependencies set thread variables on import. Preserve this job's shared resource limit.
    cls=type(os.environ);setenv=cls.__setitem__
    def limit(self,key,value):
        setenv(self,key,'1' if key in THREADS else value)
    cls.__setitem__=limit
    def guard(event,args):
        if event=='open' and args[0] is not None and not isinstance(args[0],int) and args[2]&(os.O_WRONLY|os.O_RDWR|os.O_CREAT|os.O_TRUNC):
            assert Path(args[0]).resolve().is_relative_to(HERE),args
    sys.addaudithook(guard)
    sys.path.insert(0,str(H/'c2_marked'))
    import floor_union as fu, verify_floor as vf, recheck_eriksson as er, range_four_check as fc
    import numpy as np
    er.out=HERE
    a=get(A/(SEAL+'.json'));low,hi=map(F,a['bounds'])
    cols=independent_columns();log={}
    for i,c in enumerate(cols):
        key= ('OB4_-1_0.14.7.28.21.11.4_'+str(-low) if i==0 else 'OB4_1_0.14.7.28.21.11.4_'+str(hi) if i==1 else 'LIFT4_'+SEAL)
        original=(fc.obj(key) if i<2 else fc.lifted(key,F(239,10000),F(47597,160000),F(3,10),F(1,25)))
        assert np.all(original==np.array(c,dtype=object));log[key]=len(c)
    fc.obj=lambda key:np.array(cols[0 if key.startswith("OB4_-1") else 1],dtype=object)
    fc.lifted=lambda key,*unused:np.array(cols[2],dtype=object)
    targets=[A/a[s]['source'] for s in ('negative','positive')]+[C/'c8warm239last_47597d160000_3d10.json']
    for p in targets:
        t=time.monotonic();rec=get(p);fu.enhanced(p,F(rec['minimum_cut_cost']))
        q=HERE/('external_counter_audit_'+p.name);z=get(q)
        assert z['columns']==rec['columns'] and z['differences']==0
        log[p.name]=dict(maximum=z['certified_max'],count=z['count'],sha=sha(q),seconds=time.monotonic()-t)
        emit('lift239_recount.json',log)
    print(log)
if __name__=='__main__':run()

