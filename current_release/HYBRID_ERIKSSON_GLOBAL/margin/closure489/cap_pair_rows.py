"""Order-eight product localizer for two independent unions of four-root signatures."""
import os
for opt in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):os.environ[opt]='1'
from fractions import Fraction as F
from pathlib import Path
from functools import lru_cache
import sys,json,math,itertools
import numpy as np
from scipy import sparse
HERE=Path(__file__).resolve().parent
HYBRID=HERE.parents[1]
sys.path.insert(0,str(HYBRID/'sources/second/verify'))
from verify_zero_float import gen_tf_graphs_up_to
@lru_cache(None)
def recipe(t):
    T=gen_tf_graphs_up_to(4)[4][1][t]
    masks=tuple(z for z in range(16) if all(not(T[i][j] and z>>i&1 and z>>j&1) for i,j in itertools.combinations(range(4),2)))
    return masks,sparse.load_npz(HYBRID/'global'/f'hist_4_{t}.npz').tocoo()
def values(key,cap):
    _,ti,left,right,vector=key.split('_');ti=int(ti);masks,H=recipe(ti)
    w=tuple(int(x) for x in vector.split('.'));assert len(w)==len(masks) and max(map(abs,w))<=100000
    def validate(side):
        S=[int(x) for x in side.split('.')];assert len(S)==len(set(S)) and all(x in masks and x>0 for x in S)
        assert all(i&j for i,j in itertools.combinations(S,2))
        return np.array([cap.numerator-cap.denominator*int(i in S) for i in masks],dtype=object)
    return ti,masks,validate(left),validate(right),w,H
def row(key,cap):
    cap=F(cap);assert 0<cap<=F(1,2)
    _,_,a,b,w,coo=values(key,cap)
    # The formal rank-one coefficient may exceed signed 64 bits once a large denominator is supplied.
    g=np.outer(a,b)[:,:,None,None]*np.outer(np.array(w,dtype=object),w)[None,None,:,:]
    mat=np.tile(g.ravel(),2);z=np.zeros(410,dtype=object)
    np.add.at(z,coo.row,coo.data.astype(object)*mat[coo.col])
    # Vector entries are scaled by 100000. Positive scaling may be changed by callers.
    return key,z,40320*cap.denominator**2*10**10
def key_of(t,r):
    return 'CAPPAIR4_'+str(t)+'_'+r['left']+'_'+r['right']+'_'+'.'.join(map(str,r['vector']))
def main():
    data=json.loads((HERE/'upt_matching_caps.json').read_bytes());t=json.loads((HERE/'upt_matching_joint.json').read_bytes())[next(iter(data))]['type']
    report={}
    for tag,r in data.items():
        p=[max(F(0),F.from_float(float(z))) for z in np.load(HERE/r['snapshot'])['primal']];s=sum(p);p=[x/s for x in p]
        out=[]
        for q in r['accepted']:
            k=key_of(t,q);values_by_beta={}
            for b,c in [(F(239,10000),F(93,250)),(F(19,800),F(373,1000))]:
                _,v,d=row(k,c);bill=sum(a*int(y) for a,y in zip(p,v))/d;values_by_beta[str(b)]=str(bill)
                if c==F(93,250):assert bill==F(q['new'])
            out.append(dict(family=k,prices=values_by_beta))
        report[tag]=dict(snapshot=r['snapshot'],rows=out)
    (HERE/'cap_pair_directions.json').write_text(json.dumps(report,indent=2)+'\n','utf8')
    for t,r in report.items():print(t,[(b,min(float(F(row['prices'][b])) for row in r['rows'])) for b in r['rows'][0]['prices']])
if __name__=='__main__':main()
