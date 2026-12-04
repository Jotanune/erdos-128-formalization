import os
for opt in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]='1'
from lift239_math import *
import ast, functools
def funcs(path,select,glob):
    nodes=[n for n in ast.parse(path.read_text(encoding='utf-8-sig')).body if isinstance(n,ast.FunctionDef) and n.name in select]
    exec(compile(ast.Module(nodes,type_ignores=[]),path.name,'exec'),glob);return glob
def audit(q,pairs):
    b,l,h=map(F,(q['b'],q['lo'],q['hi']));out=Counter();L,U=l/2,h/2
    for lab,wt in q['active_rows']:
        key=lab[0];k=key.split('_');assert F(wt)>0 and 4*b<=L<U<=F(1,4)
        mode=k[0]
        if mode in ('CUB','FCUB','BAL','RATES'):
            off=3 if mode=='RATES' else 2;tid=int(k[2] if mode=='RATES' else k[1]);ell=F(k[off]);g,kk=map(int,k[off+1:off+3])
            assert ell>0 and abs(g)<=1 and abs(g)+abs(1+kk)<=2
            if mode in ('CUB','BAL'):
                assert set(k[-1])<=set('+-') and len(k[-1])==pairs[tid]
            else:
                ds=int(k[-2]);v=[int(x) for x in k[-1].replace(',','.').split('.')];assert ds>0 and max(map(abs,v))<=ds and len(v)==pairs[tid]
            out[mode]+=1
            if mode in ('CUB','FCUB'):
                J=F(k[off+3]);assert abs(J)<=F(1,3)
                cc=coefs(b,ell,g,kk,J,L,U);c,u,one,c2,a,dsp,kk,zero,ds,c3=cc
                for p in (L,U):
                    for sg in (-1,1):
                        out['cubic_planes']+=1
                        out['bernstein_nodes']+=bern(c+2*b+u*p,sg*(ds+(dsp+a)*p)-(p-4*b),c2+2*b+kk*p,sg*c3)
        if key=='e2sos':
            co=list(map(F,lab[3]));d=F(1,2)-co[0];kappa=co[6];th=1-2*(co[8]+d);la=4*co[2]/th
            assert 0<th<=1 and abs(d)+abs(kappa)<=F(1,2) and la>0
            A,B,C=th*la/2,1-th,th/(2*la)
            assert co==[F(1,2)-d,F(1,2)+d,A/2,-4*b*A-2*b,-4*b*B,-4*b*C-2*b,kappa,-kappa+C/2,-d+B/2]
            out['e2sos']+=1
            if th<1:
                assert kappa>=0
                out['regional_quartic_cells']+=quartic(b,kappa,la,F(1,2)-d,h-8*b,th)
        if key=='HC':assert F(lab[2])>0;out['HC']+=1
        if mode in ('RC4','FRC4'):
            rule=k[2];assert rule=='MC' or F(rule)>0
            out[mode]+=1
    return out
globals().update(funcs(H/'c2_physical/next/cubic.py',{'coefs','ceiling'},dict(F=F,math=math,functools=functools)))
globals().update(funcs(HERE/'slab_physical_scope.py',{'bern'},dict(F=F)))
globals().update(funcs(HERE/'slab_root_orbit.py',{'quartic'},dict(Q=F,math=math)))
if __name__=='__main__':
    sys.path.insert(0,str(H/'sources/second/verify'));from verify_zero_float import gen_tf_graphs_up_to
    pair=[sum(all(not(g[i][j] and z>>i&1 and z>>j&1) for i in range(5) for j in range(i)) for z in range(32)) for g in gen_tf_graphs_up_to(5)[5][1]]
    paths=[H/s['proof'] for s in get(H/'ENTREGA_489/world_191d8000/FREEZE.json')['bins']]
    anc=get(A/(SEAL+'.json'));paths.extend(A/anc[s]['source'] for s in ('negative','positive'))
    ans={}
    for path in paths:
        ans[path.name]=audit(get(path),pair);emit('slab191_quota_gates.json',ans)
    print(sum((Counter(v) for v in ans.values()),Counter()))

