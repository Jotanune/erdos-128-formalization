from setup import *
from inspect import getsource
import joint

def integers(v,total):
    v=np.maximum(v,0.0)
    if total==0:return [0]*len(v)
    if v.sum()==0:v=np.ones_like(v)
    z=v/v.sum()*total;ans=np.floor(z).astype(np.int64)
    need=int(total-sum(map(int,ans)))
    assert 0<=need<=len(v)
    ans[np.argsort(-(z-ans))[:need]]+=1
    assert sum(map(int,ans))==total
    return list(map(int,ans))

def store_pair(key,p,q,ct,ow,count,trace):
    D=10**10
    q1=np.array(integers(q,D),dtype=np.int64);want=ct.T@q1
    n=np.zeros(1031,dtype=np.int64)
    for h,v in enumerate(want):
        ids=np.flatnonzero(ow==h);n[ids]=integers(p[ids],int(v))
    got=np.zeros(38,dtype=np.int64);np.add.at(got,ow,n)
    assert np.array_equal(got,want) and n.sum()==28*D
    rec=dict(key=key,den8=D,plain8=q1.tolist(),den6=28*D,colored6=n.tolist(),pricing_round=count,trace=trace[-1],
         max_perturbation_six=float(max(abs(p-n/(28*D)))),max_perturbation_eight=float(max(abs(q-q1/D))))
    save("pair_"+key+".json",rec)
def recover(k):
    src=getsource(joint.solve_joint)
    src=src.replace('if ub< -1e-11:', 'store_pair(key,p,q,cnt,ow,it,trace)\n        if ub< -1e-11:')
    env=dict(vars(joint),store_pair=store_pair,save=lambda n,obj:save("recovered_"+n,obj))
    exec(src,env);env["solve_joint"](k,25)
if __name__=="__main__":
    import warnings
    warnings.filterwarnings("ignore",message="Unrecognized options.*")
    for k in sys.argv[1].split(","):recover(k)
