"""Discover a separating functional; the exact lift of its rational repair checks all 410 columns."""
import os
for var in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'): os.environ[var]='1'
import warnings,gzip,pickle,json,sys
from fractions import Fraction as F
from pathlib import Path
import numpy as np
from scipy.optimize import linprog,OptimizeWarning
warnings.filterwarnings('ignore',category=OptimizeWarning)
here=Path(__file__).resolve().parent
def read(p):return json.loads(Path(p).read_bytes())
def put(name,obj): (here/name).write_text(json.dumps(obj,default=str,separators=(',',':')),encoding='utf-8')
tb=read(here/'bridge_tables.json')
counts=np.array(tb['counts'],dtype=np.int64);edges=np.array(tb['edges'],dtype=np.int64)
B=counts.T/28;E=edges.T/28
globalcols=[F(q) for q in read(here.parent/'global'/'archival_columns.json')['cap_target']['columns']]
with gzip.open(here.parent/'global'/'components_cap_target.pkl.gz') as f:raw=pickle.load(f)
assert [sum(q) for q in zip(*raw.values())]==globalcols
with gzip.open(here.parent/'global'/'physical.pkl.gz') as f:phys=pickle.load(f)
files=read(here/'bridge_adversaries.json')
def rows(lo,hi,mode):
    if mode=='extension':return np.empty((0,410)),[]
    Frows=list(E-float(lo)*B)+list(float(hi)*B-E);keys=[('l',j) for j in range(38)]+[('u',j) for j in range(38)]
    if mode in ['archival','component','full']:
        Frows+=[np.array(globalcols,dtype=float)];keys+=[('g',0)]
    if mode in ['component','full']:
        for k,r in raw.items():Frows.append(np.array(r,dtype=float));keys.append(('f',k))
    return np.array(Frows),keys
def exact_mix(lo,hi,p,y,betas):
    # Recompute the maximum column residual with exact type frequencies; a uniform intercept repairs every column.
    base=[(-v) for v in y]
    edge_weights=[F(0)]*38;other=[]
    for (kind,k),v in betas:
        if kind=='l':base[k]-=v*lo;edge_weights[k]+=v
        elif kind=='u':base[k]+=v*hi;edge_weights[k]-=v
        else:other.append((v,globalcols if kind=='g' else raw[k]))
    summands=[(i,x,z) for i,(x,z) in enumerate(zip(base,edge_weights)) if x or z]
    residuals=[sum(x*int(n[i])+z*int(e[i]) for i,x,z in summands)/F(28)+sum(v*q[j] for v,q in other) for j,(n,e) in enumerate(zip(counts,edges))]
    shift=max(residuals)
    return shift,[x+shift for x in y],sum(a*b for a,b in zip(p,y))+shift
def solve(p,lo,hi,mode,region=False):
    arr,keys=rows(lo,hi,mode)
    norms=np.maximum(np.max(np.abs(arr),axis=1),1e-10) if len(keys) else np.array([])
    wt=(arr.T/norms if len(keys) else arr.T)
    ydim=1 if region else 38
    prob=np.ones(1) if region else np.asarray(p,dtype=float)
    yblock= -np.ones((410,1)) if region else -B.T
    result=linprog(np.r_[prob,np.zeros(len(keys))],A_ub=np.column_stack((yblock,wt)),b_ub=np.zeros(410),
               bounds=[(-1.,1.)]*ydim+[(0.,1.)]*len(keys),method='highs',options={'threads':1,'time_limit':30,'primal_feasibility_tolerance':1e-10,'dual_feasibility_tolerance':1e-10})
    out=dict(status=result.status,objective=result.fun,mode=mode)
    if not result.success or result.fun>-2e-10:return out
    grid=10**11
    y=[F(round(x*grid),grid) for x in result.x[:ydim]]
    if region:y=y*38
    betas=[(key,F(round(x/scale*grid),grid)) for x,scale,key in zip(result.x[ydim:],norms,keys) if x>1e-14]
    shift,y,score=exact_mix(lo,hi,p,y,betas)
    if score<0:out.update(cert=dict(y=y,multipliers=betas,repair=shift,expected=score,lo=lo,hi=hi))
    return out
def witnesses():
    got={}
    for name,d in files.items():
        p=list(map(F,d['p6']));lo,hi=map(F,d['density']);r=F(d['density_at_p']);got[name]={}
        for mode in ('extension','density','archival','component'):
            s=solve(p,lo,hi,mode);got[name][mode]=s
        if not any('cert' in v for v in got[name].values()):
            # If fixed graph has exactly this six-site marginal then its global density is determined.
            if lo<=r<=hi:
                got[name]['point_component']=solve(p,r,r,'component')
        note=[k for k,v in got[name].items() if 'cert' in v]
        print(name,note,flush=True)
        put('bridge_separators.json',got)
def density_scan():
    p=[F(1,38)]*38
    base=(F(151,500),F(3197,10000));stack=[(*base,0)];out=[]
    while stack:
        lo,hi,depth=stack.pop()
        s=solve(p,lo,hi,'component',region=True)
        out.append(dict(lo=lo,hi=hi,depth=depth,result=s))
        if 'cert' not in s and depth<5:
            mid=(lo+hi)/2;stack.extend([(mid,hi,depth+1),(lo,mid,depth+1)])
    put('bridge_density.json',out);print('density segments closed',[(d['lo'],d['hi']) for d in out if 'cert' in d['result']],flush=True)
if __name__=='__main__':
    if 'density' in sys.argv:density_scan()
    else:witnesses()

