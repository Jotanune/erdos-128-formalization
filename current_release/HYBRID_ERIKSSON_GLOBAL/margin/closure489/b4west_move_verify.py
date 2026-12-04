import os
for opt in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]='1'
from b4west_audit import *
def main():
    optnames={'OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'};cls=type(os.environ);ori=cls.__setitem__
    def limit(self,key,value):ori(self,key,'1' if key in optnames else value)
    cls.__setitem__=limit
    def guard(event,args):
        if event=='open' and args[0] is not None and not isinstance(args[0],int) and args[2]&(os.O_WRONLY|os.O_RDWR|os.O_CREAT|os.O_TRUNC):assert Path(args[0]).resolve().is_relative_to(HERE),args
    sys.addaudithook(guard)
    sys.path.insert(0,str(H/'c2_marked'));import floor_union as fu,verify_floor as vf,recheck_eriksson as er
    er.out=HERE;old=vf.c4.extra
    def extra(k,b,l,h):return branch(k) if k.startswith('B4S_') else old(k,b,l,h)
    vf.c4.extra=extra;meta=get(BR/(ORIGINAL+'_replay.json'));ans={}
    for side in ('hi','lo'):
        p=HERE/('b4west_extend_'+side+'.json');z=get(p);s=meta['branches'][side];orig=get(BR/s['file'])
        assert F(z['hi'])>F(orig['hi']) and F(z['lo'])==F(orig['lo'])
        assert [F(z[k]) for k in ('b','minimum_cut_cost')]==[F(477,20000),F(799,20000)]
        assert F(7,25)<=F(z['lo'])<F(z['hi'])<=F(151,500)
        ex=['B4S_26_2048d4823_'+side+'_'+('2' if side=='hi' else '3')]
        assert [k[0] for k,w in z['active_rows'] if k[0].startswith(('OB4','B4S','LIFT4'))]==ex
        fu.enhanced(p,F(z['minimum_cut_cost']))
        q=HERE/('external_counter_audit_'+p.name);ctr=get(q);assert ctr['differences']==0 and ctr['columns']==z['columns'] and ctr['dual_sha']==sha(p)
        ans[side]=dict(density=[z['lo'],z['hi']],new_margin=z['exact'],sha_dual=sha(p),sha_replay=sha(q),columns=410,source_original_sha=s['sha'])
        emit('b4west_expanded_replay.json',ans)
if __name__=='__main__':main()

