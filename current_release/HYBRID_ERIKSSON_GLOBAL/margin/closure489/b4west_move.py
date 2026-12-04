"""Exact changes to both fixed portfolios when extending their right density endpoint."""
import os
THREADS={'OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'}
for opt in THREADS:os.environ[opt]='1'
from b4west_audit import *
from functools import lru_cache
import copy
cls=type(os.environ);original=cls.__setitem__
def one_thread(self,k,v):original(self,k,'1' if k in THREADS else v)
cls.__setitem__=one_thread
sys.path.insert(0,str(H/'c2_marked'))
import verify_c4_slab as c4,rooted_cut_verify as rc,fractional_root_check as frc,slabs
REP=get(BR/(ORIGINAL+'_replay.json'))
B,L,H0,I=map(F,[REP[k] for k in ('b','lo','hi','I')])
@lru_cache(None)
def repo():return slabs.repo()
@lru_cache(None)
def slope(key):
    step=F(1,10000)
    mod=rc.checked if key.startswith('RC4_') else frc.checked
    old=np.array(mod(key,B,H0,I),dtype=object)
    new=np.array(mod(key,B,H0+step,I),dtype=object)
    return (new-old)/step
@lru_cache(None)
def local(key,h):
    return c4.extra(key,B,L,h)
@lru_cache(None)
def getbase():return np.array(repo()[5]['counts'],dtype=object)
def trial(side,delta):
    rr=REP['branches'][side];orig=get(BR/rr['file']);re=get(HERE/rr['audit']);out=copy.deepcopy(orig);h=H0+delta
    assert H0<h<=F(151,500)
    sums=np.array(list(map(F,orig['columns'])),dtype=object)
    for (lab,ww),(new,_) in zip(orig['active_rows'],out['active_rows']):
        w=F(ww);key=lab[0];mode=key.split('_')[0]
        if mode in ('gram','nebase','edgebase','edgesh','RCOST','IP4','variance','cut','C060a','C060b','C086all','C086centre','lower','mincut','B4S'):continue
        if key=='upper':sums+=delta*w*getbase()[:,int(lab[1])]/28;continue
        if key=='HC':
            v=np.array([1 if a=='+' else -1 for a in lab[-1]],dtype=object);ell=F(lab[2]);mat=repo()[0][6,lab[1]]
            same=np.asarray(mat@(np.outer(v,v).astype(np.int64).ravel())).ravel().astype(object)
            mass=np.asarray(mat.sum(axis=1)).ravel().astype(object)
            sums+=delta*w*(ell*mass+same/ell)/(4*40320);continue
        if mode in ('RC4','FRC4'):
            if key.split('_')[2]!='MC':sums+=w*delta*slope(key)
            continue
        if mode in ('BAL','RATES','CUB','FCUB','LG','RHOSOS','ARMS'):
            sums+=w*(local(key,h)-local(key,H0));continue
        assert mode=='e2sos',key
        old=list(map(F,lab[3]))
        for cfg in re['params']:
            if cfg['family']!=key:continue
            d,k,la=map(F,[cfg[t] for t in ('d','k','lam')]);c=cfg['cap'] if cfg['cap']=='mantel' else F(cfg['cap'])
            if list(slabs.ucoeff(B,d,k,la,c))==old:break
        else:raise ValueError(key)
        if c=='mantel':continue
        co=list(slabs.ucoeff(B,d,k,la,h));new[3]=list(map(str,co))
        if old!=co:
            mats=repo()[2][key].reshape(410,-1,len(co));v=np.array(lab[2],dtype=object);sq=np.outer(v,v).ravel()
            tab=np.stack([mats[:,:,j].astype(object)@sq for j in range(len(co))],axis=1)
            sums+=w*tab@(np.array(co,dtype=object)-np.array(old,dtype=object))/40320
    out['columns']=list(map(str,sums));out['exact']=str(max(sums));out['hi']=str(h)
    out['role']='replay of fixed branch directions at expanded density ceiling'
    return out
def main():
    report={}
    for delta in map(F,['1/10000','1/1000000','1/100000000','1/10000000000','1/1000000000000']):
        packet={s:trial(s,delta) for s in REP['branches']};mx=[F(q['exact']) for q in packet.values()]
        report[str(delta)]=list(map(str,mx));print(delta,list(map(float,mx)),flush=True)
        if max(mx)<0:
            for s,z in packet.items():emit('b4west_extend_'+s+'.json',z)
            break
    emit('b4west_transfer_search.json',report)
if __name__=='__main__':main()

