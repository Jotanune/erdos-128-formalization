"""Randomly orient the best residual BCL cut against disjoint independent signature unions."""
import os
for opt in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="1"
from lift239_math import *
from cap_pair_rows import recipe
import numpy as np
from itertools import combinations
def arms(masks):
    out=[]
    for k in range(1,len(masks)):
        for f in combinations(range(1,len(masks)),k):
            if all(masks[i]&masks[j] for i,j in combinations(f,2)):out.append(set(f))
    return [(u,v) for i,u in enumerate(out) for v in out[i+1:] if u.isdisjoint(v)]
CURVES={'global':(F(2,47),F(0)),'diluted':(F(443,12275),F(12,491)),'right':(F(49741,943525),-F(1200,37741)),'random':(F(0),F(1,4))}
def recipe_array(n,A,B,I,mode):
    a,d=CURVES[mode];den=math.lcm(2,I.denominator,a.denominator,2*d.denominator)
    out=np.ones((2,n,n),dtype=np.int64)*int(-2*I*den)
    for i,j in itertools.product(range(n),repeat=2):
        r=i not in A|B and j not in A|B
        cross=(i in A and j in B) or (i in B and j in A)
        for e in range(2):
            c=-2*I+e*F(1,2)*(1-int(cross)-int(r))+2*a*int(r)+2*d*e*int(r)
            assert (c*den).denominator==1
            out[e,i,j]=int(c*den)
    return out,den
def run():
    masks,hist=recipe(1);n=len(masks);assert n==9 and set(masks)=={0,1,2,4,8,3,5,10,12}
    cases=get(HERE/'site7_prices.json');pairs=arms(masks);r={}
    for tag,v in cases.items():
        w=[max(F(0),F.from_float(float(z))) for z in np.load(HERE/v['snapshot'])['primal']]
        m=max(q.denominator for q in w);p=[int(q*m) for q in w];total=sum(p)
        fl=np.array([x/total for x in p]);st=(fl@hist.tocsr()).reshape(2*n*n,n*n)/40320
        exact=np.zeros(2*n**4,dtype=object);np.add.at(exact,hist.col,hist.data.astype(object)*np.array(p,object)[hist.row]);exact=exact.reshape(2*n*n,n*n)
        I=F(799,20000) if tag.startswith('p9west') else F(7949,200000)
        if tag.startswith('p9east') and tag.endswith(('761d2500','49019d160000')):I=F(1997,50000)
        # East I is certified on [151/500,8/25], west I on [7/25,151/500] for beta>=477/20000.
        jobs=[(A,B,mode) for A,B in pairs for mode in CURVES]
        coeffs=[];ds=[]
        for A,B,mode in jobs:
            z,d=recipe_array(n,A,B,I,mode);coeffs.append(z.ravel());ds.append(d)
        X=np.array(coeffs);allm=(X.astype(float)@st).reshape(-1,n,n)/np.array(ds)[:,None,None]
        vals,vec=np.linalg.eigh((allm+allm.transpose(0,2,1))/2);index=np.argsort(vals[:,0])
        wins=[]
        for ix in index[:16]:
            A,B,mode=jobs[ix];direction=np.rint(vec[ix,:,0]*100000).astype(np.int64)
            if direction[np.flatnonzero(direction)[0]]<0:direction=-direction
            mx=(X[ix].astype(object)@exact).reshape(n,n)
            top=int(direction.astype(object)@mx@direction);d=ds[ix]*total*40320*10**10
            price=F(top,d)
            if price<0:
                wins.append(dict(left=sorted(masks[a] for a in A),right=sorted(masks[a] for a in B),mode=mode,direction=list(map(int,direction)),price=price))
        r[tag]=dict(sha=v['sha'],I=I,policies=len(jobs),min_numeric=float(vals[index[0],0]),negative_spectrum=int(np.count_nonzero(vals[:,0]<-1e-14)),wins=wins)
        print(tag,len(jobs),len(wins),r[tag]['min_numeric'],flush=True)
        emit('slab477_residual_results.json',r)
if __name__=='__main__':run()

