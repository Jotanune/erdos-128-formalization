import os
for opt in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]='1'
from lift239_math import *
import numpy as np
from functools import lru_cache
BR=C/'branch4'
ORIGINAL='p9west2385_5683d20000_1847d6400'
@lru_cache(None)
def joint():
    idx=degreeindex();out=[]
    for mask in get(H/'audit/bridge_tables.json')['graph8_masks']:
        g=matrix(mask,8);q=np.zeros((7,7),dtype=np.int64)
        for S in itertools.combinations(range(8),4):
            t=tuple(i for i in range(8) if i not in S);q[idx[ds(g,S)],idx[ds(g,t)]]+=1
        assert np.all(q==q.T) and q.sum()==70;out.append(q)
    return np.array(out)
def branch(key):
    _,ms,p,side,j=key.split('_');ms=int(ms);p=F(p.replace('d','/'));j=int(j)
    assert 0<ms<127 and 0<p<1 and side in ('lo','hi') and 0<=j<7
    Q=joint()[:,:,j].astype(object)
    return Q@np.array([F(1-2*(side=='lo'))*(int(bool(ms&(1<<i)))-p)/70 for i in range(7)],dtype=object)
def run():
    from fractions import Fraction
    THREADS={'OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'}
    cls=type(os.environ);original=cls.__setitem__
    def limit(self,key,value):original(self,key,'1' if key in THREADS else value)
    cls.__setitem__=limit
    def guard(event,args):
        if event=='open' and args[0] is not None and not isinstance(args[0],int) and args[2]&(os.O_WRONLY|os.O_RDWR|os.O_CREAT|os.O_TRUNC):
            assert Path(args[0]).resolve().is_relative_to(HERE),args
    sys.addaudithook(guard)
    sys.path.insert(0,str(H/'c2_marked'));import floor_union as fu,verify_floor as vf,recheck_eriksson as er
    er.out=HERE;rep=get(BR/(ORIGINAL+'_replay.json'));assert rep['exhaustive']
    b,l,h,I=map(F,[rep['b'],rep['lo'],rep['hi'],rep['I']]);assert [b,l,h,I]==list(map(F,['477/20000','5683/20000','1847/6400','799/20000']))
    assert rep['mask']==26 and F(rep['pivot'])==F(2048,4823)
    old=vf.c4.extra
    def extra(k,b,l,h):return branch(k) if k.startswith('B4S_') else old(k,b,l,h)
    vf.c4.extra=extra;d={}
    for side,j in [('hi',2),('lo',3)]:
        rr=rep['branches'][side];p=BR/rr['file'];z=get(p);assert sha(p)==rr['sha']
        keys=[(k,w) for k,w in z['active_rows'] if k[0].startswith(('B4S_','LIFT4_','OB4_'))]
        expected='B4S_26_2048d4823_'+side+'_'+str(j)
        assert len(keys)==1 and keys[0][0]==[expected] and F(keys[0][1])>0
        assert [F(z[k]) for k in ('b','lo','hi','minimum_cut_cost')]==[b,l,h,I] and len(z['columns'])==410
        fu.enhanced(p,I)
        ctr=HERE/rr['audit'];assert sha(ctr)==rr['audit_sha'] and get(ctr)['columns']==z['columns'] and F(z['exact'])==F(rr['maximum'])<0
        d[side]=dict(file=p.name,sha=sha(p),second_sha=sha(ctr),branch_label=keys[0],maximum=rr['maximum'],sums=len(z['active_rows']))
        emit('b4west_exact.json',d)
    print(d)
if __name__=='__main__':run()

